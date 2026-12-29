#!/usr/bin/env python3
"""Evaluate the program of each circuit module in Lean and compare it with the database's exact evaluator.

For each circuit record of the catalogue database, the module circuits/Circuits/<ID>.lean of this
repository defines its program as the Lean function `Circuits.<ID>.program`. This script draws
exact input points and writes Lean files that import the modules, thirty circuits to a file.
For computable programs it prints the outputs at rational or residue points. For noncomputable
programs with exact coordinates it generates sample equalities and proofs in the scalar field.
It runs Lean on these files and compares each printed output with
the value that the database computes at the same point. The database's value comes from `rational_values` of its
tools/circuits.py, which evaluates the program exactly as rational functions of the inputs, and
the script evaluates these functions at the point. With --direct it instead evaluates gates
at each point, which also works for programs too large to expand as polynomials.

A point is redrawn when a divisor of the program, or a denominator of an output, vanishes there,
so that every quotient and reciprocal is defined at the points that the script keeps. Each prime
that the modules assume invertible receives the instance `invertibleOfNonzero` over the rational
numbers. The script fails when a module is missing, when Lean prints no value for some point, or
when a printed value differs from the database's value. A module whose program is defined over the
real numbers, for a circuit with algebraic constants, has no exact rational values and is skipped.

    python3 code/check_circuit_values.py                          # three points for each circuit
    python3 code/check_circuit_values.py --points 5 --seed 7
    python3 code/check_circuit_values.py --lean "lake env lean"   # the command that runs Lean

Lean runs from the root of this repository, so that the default command `lake env lean` finds the
built modules, which must be up to date.
"""

import argparse
import importlib.util
import random
import re
import shlex
import subprocess
import sys
import tempfile
from fractions import Fraction
from math import gcd
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]
MODULES = ROOT / "circuits" / "Circuits"
RESULT = re.compile(r"^(C\d{6}) (\d+) \[(.*)\]$", re.M)


def load_checker(database):
    """The circuit parser and exact evaluator of the database checkout."""
    path = database / "tools" / "circuits.py"
    spec = importlib.util.spec_from_file_location("database_circuits", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def value_at(poly, point):
    out = Fraction(0)
    for monomial, c in poly.items():
        term = Fraction(c)
        for j in monomial:
            term *= point[j]
        out += term
    return out


def fraction_at(pair, point):
    """The value of a rational function (numerator, denominator) at a point, or None where it is undefined."""
    num, den = pair
    d = value_at(den, point)
    return None if d == 0 else value_at(num, point) / d


def draw(rng, size):
    return [Fraction(rng.randint(-20, 20), rng.randint(1, 7)) for _ in range(size)]


def points_for(checker, program, count, rng, modulus=None):
    """Sample rational or residue points with the database's exact outputs.

    Each divisor must be nonzero over the rationals or a unit modulo the chosen modulus.
    A program with real algebraic constants receives no exact sample points.
    """
    if getattr(program, "algebraic", None):
        return []
    if modulus is not None and getattr(program, "field", None) is not None:
        raise ValueError("residue point checks require scalar constants")
    wires = checker.rational_values(program)
    divisors = [line.args[-1] for line in program.lines if line.divides]
    size = len(program.input_names())
    found = []
    for _ in range(100 * count):
        if len(found) == count:
            break
        point = draw(rng, size) if modulus is None else [rng.randrange(modulus) for _ in range(size)]
        divisor_values = [fraction_at(wires[name], point) for name in divisors]
        if any(value in (None, 0) for value in divisor_values):
            continue
        if modulus is not None and any(gcd(value.numerator * value.denominator, modulus) != 1
                                       for value in divisor_values):
            continue
        values = [fraction_at(wires[name], point) for name in program.outputs]
        if None in values:
            continue
        if modulus is not None:
            if any(gcd(value.denominator, modulus) != 1 for value in values):
                continue
            values = [value.numerator * pow(value.denominator, -1, modulus) % modulus for value in values]
        found.append((point, values))
    if len(found) < count:
        raise ValueError("no point avoids the zeros of the divisors")
    return found


def direct_points(program, count, rng, modulus=None):
    """Evaluate each scalar wire at the sample before expanding any polynomial.

    A quotient requires a nonzero divisor in a field and a unit in a residue ring.
    Constants and weights have to be defined everywhere in the chosen scalars.
    """
    if program.algebraic or program.field is not None:
        raise ValueError("the direct evaluator expects scalar rational constants")
    if modulus is not None and modulus <= 1:
        raise ValueError("the residue modulus must exceed one")

    def scalar(c):
        c = Fraction(c)
        if modulus is None:
            return c
        if gcd(c.denominator, modulus) != 1:
            raise ValueError(f"the denominator of {c} is not a unit modulo {modulus}")
        return c.numerator * pow(c.denominator, -1, modulus) % modulus

    names = program.input_names()
    constants = {key: scalar(c) for key, c in program.constants.items()}
    found = []
    for _ in range(100 * count):
        point = draw(rng, len(names)) if modulus is None else [rng.randrange(modulus) for _ in names]
        wires = dict(zip(names, point))
        wires.update(constants)
        for line in program.lines:
            if line.is_product:
                a, b = line.factors
                value = scalar(line.coefficient) * wires[a] * wires[b]
            elif line.is_fma:
                a, b, c = line.args
                value = wires[a] * wires[b] + wires[c]
            elif line.divides:
                divisor = wires[line.args[-1]]
                if divisor == 0 or (modulus is not None and gcd(divisor, modulus) != 1):
                    break
                dividend = 1 if line.is_reciprocal else wires[line.args[0]]
                value = dividend / divisor if modulus is None else dividend * pow(divisor, -1, modulus)
            else:
                value = sum(scalar(c) * wires[name] for c, name in line.terms)
            wires[line.name] = value if modulus is None else value % modulus
        else:
            found.append((point, [wires[name] for name in program.outputs]))
            if len(found) == count:
                return found
    raise ValueError("too few points have invertible divisors")


def lean_rational(c):
    return f"({c.numerator} : ℚ)" if c.denominator == 1 else f"({c.numerator} / {c.denominator} : ℚ)"


def lean_vectors(program, point, render=lean_rational):
    """Print each input vector, using a balanced lookup for long vectors.

    Nested vector literals with many rational entries are expensive to elaborate.
    For a wide input, bisect its index interval until a single coordinate remains.
    The leaves are the same rendered constants in the original coordinate order.
    """
    def vector(entries):
        if len(entries) <= 24:
            return "![" + ", ".join(entries) + "]"

        def lookup(lo, hi):
            if lo + 1 == hi:
                return entries[lo]
            mid = (lo + hi) // 2
            return f"(if i.val < {mid} then {lookup(lo, mid)} else {lookup(mid, hi)})"

        return f"(fun i => {lookup(0, len(entries))})"

    out, k = [], 0
    for group in program.inputs:
        out.append(vector([render(c) for c in point[k:k + len(group)]]))
        k += len(group)
    return " ".join(out)


def extension_point_tests(cid, program, module_text, count, rng):
    """Evaluate integral gates in the field's power basis and certify each reduction in Lean."""
    import sympy
    if not all(s in module_text for s in ("abbrev F : Type := AdjoinRoot", "noncomputable abbrev gen : F",
                                             "theorem hg :", "theorem hp :")):
        raise ValueError("the extension field program has no power-basis certificate")
    path = Path(__file__).with_name("circuit_field_constants.py")
    spec = importlib.util.spec_from_file_location("circuit_field_constants", path)
    rule = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rule)
    field = rule.Field(program.field)
    x = sympy.Symbol("g")
    modulus = sympy.Poly(sum(c * x**i for i, c in enumerate(field.modulus)), x, domain=sympy.ZZ)
    if modulus.LC() != 1:
        raise ValueError("the extension modulus must be monic")

    def render(expr):
        return rule.lean_poly(expr, {x: "gen"})

    def integer(coef):
        if coef.denominator != 1:
            raise ValueError("expected integral gates over the field")
        return sympy.Integer(coef.numerator)

    lines = []
    for _ in range(count):
        wires = {name: field.sympy_element([rng.randrange(field.p) for _ in range(field.degree)], x)
                 for name in program.input_names()}
        for name, c in program.constants.items():
            wires[name] = (field.sympy_element(field.reduce(list(c.coefficients)), x)
                           if name in program.elements else integer(c))
        for gate in program.lines:
            if gate.is_product:
                a, b = gate.factors
                value = integer(gate.coefficient) * wires[a] * wires[b]
            elif gate.is_fma:
                a, b, c = gate.args
                value = wires[a] * wires[b] + wires[c]
            elif gate.divides:
                raise ValueError("the field point test requires a division-free circuit")
            else:
                value = sum((integer(c)*wires[n] for c, n in gate.terms), sympy.Integer(0))
            wires[gate.name] = sympy.expand(value)
        inputs = " ".join("![" + ", ".join(render(wires[n]) for n in group) + "]" for group in program.inputs)
        outputs, proofs = [], []
        for name in program.outputs:
            value = sympy.Poly(wires[name], x, domain=sympy.ZZ)
            quotient, rest = value.div(modulus)
            expected = field.sympy_element(field.reduce([int(rest.nth(i)) for i in range(field.degree)]), x)
            outputs.append(render(expected))
            error = sympy.expand((rest.as_expr() - expected) / field.p)
            if not all(v.is_integer for v in error.as_coefficients_dict().values()):
                raise ValueError("the residual does not vanish in the input characteristic")
            terms = [f"({render(coef)} : F) * {lemma}"
                     for coef, lemma in ((quotient.as_expr(), "hg"), (error, "hp")) if coef != 0]
            proofs.append("linear_combination " + " + ".join(terms) if terms else "ring")
        lines.extend([f"open Circuits.{cid} in", "set_option maxHeartbeats 4000000 in",
                      f"example : Circuits.{cid}.program {inputs} = ![{', '.join(outputs)}] := by",
                      "  funext k", f"  simp only [Circuits.{cid}.program]", "  fin_cases k",
                      "  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]"])
        for i, proof in enumerate(proofs):
            if proof != "ring":
                lines.append(f"  case «{i}» => {proof}")
        if any(n not in program.input_names() and pr == "ring" for n,pr in zip(program.outputs,proofs)):
            lines.append("  all_goals ring")
    return lines


def exact_coordinate_tests(cid, program, checker, signature, module_text, count, rng):
    """Check rational samples in the kernel where the scalar type is noncomputable.

    Evaluate the gate file independently in the database's polynomial ring. For a
    root of unity keep its powers symbolic. The circuit constants of each such
    linear map are already reduced in the power basis, so these sample identities
    use no approximation to the root and require only ring normalization.
    """
    if program.algebraic:
        # An isolated real root has no exact rational point evaluator.
        return []
    field = program.field
    if isinstance(field, checker.FiniteField):
        return extension_point_tests(cid, program, module_text, count, rng)
    params = ""
    args = ""
    generator = None
    if isinstance(field, checker.CyclotomicField):
        if signature.startswith("(F : Type*) [Field F] (q : F)"):
            params, args = " (F : Type*) [Field F] (q : F)", " F q"
            generator = "q"
        elif "→ ℂ" in signature and "noncomputable abbrev z : ℂ :=" in module_text:
            generator = f"Circuits.{cid}.z"
        else:
            raise ValueError("no exact point rule for this cyclotomic signature")
    elif field is not None or "→ ℝ" not in signature:
        raise ValueError("unsupported noncomputable coordinates")
    wires = checker.rational_values(program)
    lines = []
    for _ in range(count):
        point = [rng.randint(-4, 4) for _ in program.input_names()]
        answers = []
        for name in program.outputs:
            num, den = wires[name]
            if den != {(): 1}:
                raise ValueError("point proofs expect polynomial outputs")
            coeffs = {}
            for monomial, c in num.items():
                v = Fraction(c)
                degree = 0
                for a in monomial:
                    if generator and a == field.variable:
                        degree += 1
                    else:
                        v *= point[a]
                coeffs[degree] = coeffs.get(degree, 0) + v
            terms = []
            for d, c in sorted(coeffs.items()):
                if not c:
                    continue
                value = f"({c.numerator})" if c.denominator == 1 else f"({c.numerator} / {c.denominator})"
                terms.append(value if d == 0 else f"{value} * {generator} ^ {d}")
            answers.append(" + ".join(terms) or "0")
        x = " ".join("![" + ", ".join(str(point[program.input_names().index(a)]) for a in group) + "]"
                     for group in program.inputs)
        lines += ["set_option maxHeartbeats 4000000 in",
                  f"example{params} : Circuits.{cid}.program{args} {x} =",
                  "    ![" + ",\n      ".join(answers) + "] := by",
                  "  funext k",
                  "  fin_cases k",
                  *([f"  all_goals simp [Circuits.{cid}.program]", "  all_goals ring"] if generator else
                    [f"  all_goals norm_num [Circuits.{cid}.program]"])]
    return lines


def binary_extension_lines(cid, program, count, rng):
    """Check binary linear maps on two coefficients using a symbolic basis vector.

    Represent each element by a + b z with binary digits a and b. The identities
    hold for every z in characteristic two, in particular for the polynomial
    basis generator of a four-element field.
    """
    if program.constants or any(line.is_product or line.is_fma or line.divides for line in program.lines):
        raise ValueError("the symbolic binary check expects a linear program without constants")

    def vector(values):
        return "![" + ", ".join(f"{a % 2} + {b % 2} * z" for a, b in values) + "]"

    lines = []
    for _ in range(count):
        digits = {name: rng.randrange(4) for name in program.input_names()}
        wires = {name: (x % 2, x // 2) for name, x in digits.items()}
        inputs = " ".join(vector(wires[name] for name in group) for group in program.inputs)
        for line in program.lines:
            if any(c.denominator != 1 for c, _ in line.terms):
                raise ValueError("the symbolic binary check expects integral coefficients")
            wires[line.name] = tuple(sum(int(c) * wires[n][j] for c, n in line.terms) for j in range(2))
        outputs = vector(wires[name] for name in program.outputs)
        lines += ["example (R : Type) [CommRing R] [CharP R 2] (z : R) :",
                  f"    Circuits.{cid}.program R {inputs} = {outputs} := by",
                  "  funext k", f"  simp only [Circuits.{cid}.program]", "  fin_cases k",
                  "  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]"]
        remaining = False
        for i, name in enumerate(program.outputs):
            a, b = (x // 2 for x in wires[name])
            if a or b:
                lines += [f"  case «{i}» =>",
                          "    have h : (2 : R) = 0 := by simpa using CharP.cast_eq_zero R 2",
                          f"    linear_combination ({a} + {b} * z) * h"]
            elif name not in program.input_names():
                remaining = True
        if remaining:
            lines.append("  all_goals ring")
    return lines


def sample_lines(cid, module_text, checker, program, points, rng, *, direct=False, prime=None):
    """Construct printed evaluations or kernel-checked examples for the actual scalar type."""
    lines, expected = [], {}
    program_header = re.search(r"^(?:noncomputable )?def program\s+(.*?)\s*:=", module_text, re.M | re.S)
    if not program_header:
        if program.algebraic:
            return lines, expected
        raise ValueError("cannot read the signature of the circuit's Lean program")
    signature = " ".join(program_header[1].split())
    if program_header[0].startswith("noncomputable") or isinstance(program.field, checker.CyclotomicField):
        return exact_coordinate_tests(cid, program, checker, signature, module_text, points, rng), expected
    theorem = re.search(r"^theorem correct\s+(.*?)\s*:=", module_text, re.M | re.S)
    theorem_header = " ".join(theorem[1].split()) if theorem else ""
    fixed = next((match for header in (signature, theorem_header)
                  if (match := re.search(r"→ \(?ZMod (\d+)\b", header))), None)
    characteristic = re.search(r"\[CharP \w+ (\d+)\]", signature + " " + theorem_header)
    modulus = None
    if fixed:
        modulus = int(fixed[1])
    elif characteristic:
        modulus = int(characteristic[1]) or None
    if prime is not None:
        if type(prime) is not int or not 2 <= prime <= 2**32 or not checker._is_prime(prime):
            raise ValueError("the point field needs a prime characteristic")
        if (modulus is not None and prime != modulus) or "[CharZero " in theorem_header:
            raise ValueError("the requested prime conflicts with the theorem")
        modulus = prime
    if modulus == 2 and "≃ Fin 4)" in theorem_header and "[Algebra " in theorem_header:
        return binary_extension_lines(cid, program, points, rng), expected
    primes = sorted({int(p) for p in re.findall(r"\[Invertible \((\d+) : \w+\)\]", signature)})
    generic = bool(re.match(r"\(\w+ : Type\*?\)", signature))
    if modulus is None and not generic:
        raise ValueError("the circuit's fixed scalar type has no point evaluator")
    if modulus is None:
        ring, render = "ℚ", lean_rational
        lines.extend(f"local instance : Invertible ({p} : ℚ) := invertibleOfNonzero (by norm_num)" for p in primes)
    else:
        if modulus < 2:
            raise ValueError("residue point checks require a modulus greater than one")
        ring = f"(ZMod {modulus})"

        def render(value):
            return f"({value} : {ring})"

        if "[Field " in signature and checker._is_prime(modulus):
            lines.append(f"local instance : Fact (Nat.Prime {modulus}) := ⟨by decide⟩")
        for p in primes:
            lines.extend([f"local instance : Invertible ({p} : {ring}) where",
                          f"  invOf := {pow(p, -1, modulus)}",
                          "  invOf_mul_self := by decide", "  mul_invOf_self := by decide"])
    if direct:
        found = direct_points(program, points, rng, modulus)
    else:
        found = points_for(checker, program, points, rng, modulus)
    ring_arg = f" {ring}" if generic else ""
    for k, (point, vals) in enumerate(found):
        expected[(cid, k)] = vals
        result = f"Circuits.{cid}.program{ring_arg} {lean_vectors(program, point, render)}"
        if direct and modulus is not None and len(program.outputs) > 24:
            values = f"(List.ofFn ({result})).map (fun x : {ring} => x.val)"
            lines.append(f'#eval IO.println s!"{cid} {k} {{{values}}}"')
            continue
        sequence = f"fun k => (({result}) k).val" if modulus is not None else result
        lines.append(f'#eval IO.println s!"{cid} {k} {{List.ofFn ({sequence})}}"')
    return lines, expected


def parse_list(text):
    return [Fraction(item.strip()) for item in text.split(",")] if text.strip() else []


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--database", type=Path, default=ROOT.parent / "database",
                        help="checkout of the catalogue database (default: the one beside this repository)")
    parser.add_argument("--points", type=int, default=3, help="points for each circuit (default: 3)")
    parser.add_argument("--seed", type=int, default=1, help="seed of the random points (default: 1)")
    parser.add_argument("--lean", default="lake env lean", help="the command that runs Lean on a file")
    parser.add_argument("--batch", type=int, default=30,
                        help="circuits for each run of Lean, which imports their modules (default: 30)")
    parser.add_argument("--keep", type=Path, help="also write the Lean files, one after another, to this path")
    parser.add_argument("--only", nargs="+", help="check just the given circuit identifiers")
    parser.add_argument("--direct", action="store_true",
                        help="evaluate scalar gates at each point before expanding any polynomials")
    args = parser.parse_args()
    if args.points < 1 or args.batch < 1:
        parser.error("--batch and --points must be positive")
    database = args.database.resolve()
    checker = load_checker(database)
    rng = random.Random(args.seed)
    records = [(yaml.safe_load(path.read_text(encoding="utf-8")), path.parent)
               for path in sorted((database / "circuits").glob("*/circuit.yml"))]
    if args.only:
        selected = set(args.only)
        missing = selected - {record["id"] for record, _ in records}
        if missing:
            parser.error(f"unknown circuit identifiers: {sorted(missing)}")
        records = [(record, path) for record, path in records if record["id"] in selected]
    failures, expected, batches, skipped = [], {}, [], 0
    certified, proofs = 0, 0
    for record, directory in sorted(records, key=lambda item: item[0]["id"]):
        key = record["id"]
        module = MODULES / f"{key}.lean"
        if not module.is_file():
            failures.append(f"{key}: has no module")
            continue
        source = module.read_text(encoding="utf-8")
        try:
            program = checker.parse((directory / record["file"]).read_text(encoding="utf-8"))
            lines, values = sample_lines(key, source, checker, program, args.points, rng, direct=args.direct)
        except (ValueError, ArithmeticError, checker.TooLarge, checker.CircuitError) as error:
            failures.append(f"{key}: {error}")
            continue
        if not lines and program.algebraic:
            skipped += 1
            continue
        count = sum(line.startswith("example ") for line in lines)
        if len(values) + count != args.points:
            failures.append(f"{key}: generated {len(values) + count} checks for {args.points} points")
            continue
        if not batches or len(batches[-1][0]) == args.batch:
            batches.append(([], [], 0))
        imports, checks, examples = batches[-1]
        imports.append(f"import Circuits.{key}")
        checks.extend([f"namespace Check{key}", *lines, f"end Check{key}", ""])
        batches[-1] = imports, checks, examples + count
        expected.update(values)
        proofs += count
    printed, texts = {}, []
    with tempfile.TemporaryDirectory() as folder:
        for number, (imports, evals, count) in enumerate(batches):
            text = "\n".join(imports + [""] + evals) + "\n"
            texts.append(text)
            path = Path(folder) / f"CircuitValues{number}.lean"
            path.write_text(text, encoding="utf-8")
            run = subprocess.run([*shlex.split(args.lean), str(path)], cwd=ROOT, capture_output=True, text=True)
            printed |= {(key, int(k)): parse_list(values) for key, k, values in RESULT.findall(run.stdout)}
            if run.returncode != 0:
                failures.append(f"Lean failed on batch {number}:\n" + (run.stdout + run.stderr)[-4000:])
            else:
                certified += count
    if args.keep:
        args.keep.write_text("\n\n".join(texts), encoding="utf-8")
    agree = 0
    for point, values in expected.items():
        got = printed.get(point)
        if got is None:
            failures.append(f"{point[0]}: Lean printed no value at point {point[1]}")
        elif got != values:
            failures.append(f"{point[0]}: at point {point[1]} Lean gives {', '.join(map(str, got))}, and the database "
                            f"gives {', '.join(map(str, values))}")
        else:
            agree += 1
    for message in failures:
        print(f"check_circuit_values: {message}", file=sys.stderr)
    circuits = len(records) - skipped
    note = f" Skipped {skipped} circuits over the real numbers with algebraic constants." if skipped else ""
    print(f"{agree} of {len(expected)} evaluations agree and {certified} of {proofs} sample equalities "
          f"are proved, over {circuits} circuits.{note}")
    return int(bool(failures))


if __name__ == "__main__":
    sys.exit(main())
