"""The proof rule of code/circuit_to_lean.py for circuits with constants in a cyclotomic field.

A circuit with complex constants declares the field Q(ζ_N) on its field line, and its constants are polynomials in
z := ζ_N with rational coefficients. The Lean module gives z a value: `Complex.exp (2 * Real.pi * Complex.I / N)`, or
`Complex.I` for N = 4, for a discrete Fourier transform over the complex numbers, or the primitive root of unity q
that the map's Lean definition takes as a parameter, as for the Fourier transform of a Verlinde algebra. The proof
derives Φ_N(z) = 0 from z being a primitive N-th root of unity, for N a prime power or twice an odd prime. A root of
the map that is the inverse of z, such as `Complex.exp (-2 * Real.pi * Complex.I / N)` or `q⁻¹`, enters with the
fact that its product with z is 1. Each output closes with `linear_combination`, whose coefficients this module
computes by replacing that inverse with z^(N-1) and dividing the rest by Φ_N(z).

The script code/circuit_to_lean.py calls module_text for every circuit whose program declares a cyclotomic field.
Run directly, this module writes the Lean module of one circuit file:

    python3 code/circuit_complex_constants.py <circuit.txt> --map M001254 --key C000999
"""

import argparse
import importlib.util
import re
import sys
from fractions import Fraction
from pathlib import Path

import yaml

try:
    import sympy
except ImportError:
    # applies() needs no sympy, so that the general rules run without it
    sympy = None

ROOT = Path(__file__).resolve().parents[1]
SUPPORT = "Circuits.Support.Cyclotomic"
SUMS = {1: "Fin.sum_univ_one", 2: "Fin.sum_univ_two", 3: "Fin.sum_univ_three", 4: "Fin.sum_univ_four",
        5: "Fin.sum_univ_five", 6: "Fin.sum_univ_six", 7: "Fin.sum_univ_seven", 8: "Fin.sum_univ_eight"}
LARGE_SUMS = ["Fin.sum_univ_succ", "Fin.sum_univ_zero", "Fin.val_succ", "Fin.succ_zero_eq_one", "Fin.succ_one_eq_two"]
MATRIX = ["Matrix.mulVecLin_apply", "Matrix.mulVec", "dotProduct", "Matrix.of_apply"]
BASIS = ["LinearMap.coe_comp", "Function.comp_apply", "LinearEquiv.coe_coe", "Module.Basis.equivFun_apply",
         "Module.Basis.repr_sum_self"]
INDICES = ["Fin.isValue", "Fin.val_zero", "Fin.val_one", "Fin.val_two", "Fin.coe_ofNat_eq_mod", "Nat.reduceMod",
           "Nat.cast_ofNat", "Nat.cast_zero", "Nat.cast_one", "Nat.reduceSub", "Nat.reduceAdd", "Nat.reduceMul",
           "Nat.reducePow", "Fin.zero_eta", "Fin.mk_one", "Fin.reduceFinMk"]
LAURENT = ["Finset.sum_range_succ", "Finset.sum_range_zero", "Int.reduceSub", "Int.reduceMul", "Int.reduceNeg",
           "Int.reduceAdd", "zpow_neg", "zpow_ofNat", "zpow_zero", "Int.cast_ofNat"]


class ComplexError(Exception):
    """A circuit, or the map it computes, that this rule cannot prove."""


def _sibling(name):
    """A script of this directory, loaded once from its path."""
    if name not in sys.modules:
        spec = importlib.util.spec_from_file_location(name, Path(__file__).with_name(f"{name}.py"))
        sys.modules[name] = module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
    return sys.modules[name]


def _factor(n):
    out, p = [], 2
    while p * p <= n:
        while n % p == 0:
            out.append(p)
            n //= p
        p += 1
    return out + ([n] if n > 1 else [])


class Cyclotomic:
    """Q(ζ_N) as the rationals' polynomials in z modulo Φ_N, elements as tuples of Fractions from degree 0 up."""

    def __init__(self, order, modulus):
        self.order, self.modulus = order, tuple(int(c) for c in modulus)
        self.degree = len(self.modulus) - 1
        factors = _factor(order)
        if len(set(factors)) == 1:
            self.kind = ("prime-power", factors[0], len(factors))
        elif order % 4 == 2 and len(_factor(order // 2)) == 1:
            self.kind = ("twice-prime", order // 2)
        else:
            self.kind = None

    def reduce(self, coefficients):
        a = [Fraction(c) for c in coefficients]
        while len(a) > self.degree:
            c = a.pop()
            shift = len(a) - self.degree
            for i, v in enumerate(self.modulus[:-1]):
                a[shift + i] -= c * v
        return tuple(a + [Fraction(0)] * (self.degree - len(a)))

    def power(self, e):
        return self.reduce([0] * (e % self.order) + [1])

    def add(self, a, b):
        return self.reduce([x + y for x, y in zip(a, b)])

    def symbolic(self, a, gen):
        return sum((sympy.Rational(c.numerator, c.denominator) * gen ** k for k, c in enumerate(a)), sympy.Integer(0))

    def modulus_poly(self, gen):
        return sum((c * gen ** k for k, c in enumerate(self.modulus)), sympy.Integer(0))


def element_text(a, gen):
    """An element as a Lean polynomial in the generator, such as `(-1 - z)`."""
    terms = []
    for e in range(len(a) - 1, -1, -1):
        c = Fraction(a[e])
        if not c:
            continue
        power = gen if e == 1 else ("1" if e == 0 else f"{gen} ^ {e}")
        m = abs(c)
        number = str(m.numerator) if m.denominator == 1 else f"({m.numerator} / {m.denominator})"
        body = power if m == 1 else (number if e == 0 else f"{number} * {power}")
        terms.append((" - " if c < 0 else " + ") + body if terms else ("-" if c < 0 else "") + body)
    text = "".join(terms) or "0"
    return f"({text})" if len(terms) > 1 or text.startswith("-") else text


class Map:
    """A map that the rule reads: its size, matrix, Lean statement, the value of the generator, the inverse root of
    the map, and the steps that unfold its definition."""

    def __init__(self, decl, values, field):
        self.decl, self.values, self.field = decl, values, field
        found = re.fullmatch(r"Catalogue\.discreteFourierTransformOfLength(\d+)", decl)
        if found:
            self.fourier(int(found.group(1)))
        elif decl == "Catalogue.verlindeA1FusionFourierTransform":
            self.verlinde()
        else:
            raise ComplexError(f"the rule for cyclotomic constants has no reading of {decl}")

    def fourier(self, n):
        F = self.field
        if F.order != n:
            raise ComplexError(f"the discrete Fourier transform of length {n} has its roots in Q(zeta_{n}), and the "
                               f"circuit declares Q(zeta_{F.order})")
        self.size, self.generic, self.gen, self.scalars = n, False, "z", "ℂ"
        self.rows = [[F.power((n - 1) * j * k) for j in range(n)] for k in range(n)]
        if n == 4:
            self.gen_value, self.primitive, self.root = "Complex.I", "Complex.isPrimitiveRoot_I", None
        else:
            self.gen_value = f"Complex.exp (2 * Real.pi * Complex.I / {n})"
            self.primitive = f"by simpa using Complex.isPrimitiveRoot_exp {n} (by norm_num)"
            self.root = (f"Complex.exp (-2 * Real.pi * Complex.I / {n})",
                         "by\n    show Complex.exp _ * Complex.exp _ = 1\n    rw [← Complex.exp_add]\n    ring_nf\n"
                         "    simp")
        self.statement = f"discreteFourierTransformOfLength{n} (∑ i, x i • CyclicGroupAlgebras.basis {n} ℂ i)"
        sums = [SUMS[n]] if n in SUMS else ["enumerateInputs"]
        self.unfold = [[self.decl, "Catalogue.discreteFourierTransform", *BASIS], [*MATRIX, *sums, *INDICES]]
        self.lean_entry = lambda k, j, gen, inverse: (-gen if n == 4 else inverse) ** (j * k)

    def verlinde(self):
        F = self.field
        k = int(self.values.get("k", 0))
        if F.order != 2 * (k + 2):
            raise ComplexError(f"the Verlinde transform at level {k} has its roots in Q(zeta_{2 * (k + 2)}), and the "
                               f"circuit declares Q(zeta_{F.order})")
        self.size, self.generic, self.gen, self.scalars = k + 1, True, "q", "F"
        self.rows = []
        for l in range(k + 1):
            row = []
            for i in range(k + 1):
                value = F.reduce([0])
                for j in range(i + 1):
                    value = F.add(value, F.power((l + 1) * (i - 2 * j)))
                row.append(value)
            self.rows.append(row)
        self.gen_value, self.primitive = None, None
        self.root = ("q⁻¹", "inv_mul_cancel₀ (hq.ne_zero (by norm_num))")
        self.statement = f"verlindeA1FusionFourierTransform {k} F q hq (∑ i, x i • VerlindeFusionAlgebrasA1.basis {k} F i)"
        sums = [SUMS[k + 1]] if k + 1 in SUMS else LARGE_SUMS
        self.unfold = [[self.decl, *BASIS],
                       [*MATRIX, *sums, "Catalogue.VerlindeFusionAlgebrasA1.qInt", *LAURENT, *INDICES]]

        def lean_entry(l, i, gen, inverse):
            total = sympy.Integer(0)
            for j in range(i + 1):
                e = (l + 1) * (i - 2 * j)
                total += gen ** e if e >= 0 else inverse ** (-e)
            return total
        self.lean_entry = lean_entry


def applies(db, record, directory):
    """Whether this rule proves the circuit of a record: its file declares a cyclotomic field."""
    if record.get("format", "circuit-text") != "circuit-text":
        return False
    try:
        program = db.checker.parse((Path(directory) / record["file"]).read_text(encoding="utf-8"))
    except (OSError, db.checker.CircuitError):
        return False
    return hasattr(program.field, "order")


class Proof:
    def __init__(self, checker, program, mapping, values, key, file_path, name, error=ComplexError):
        self.program, self.mapping, self.key, self.file_path, self.name, self.error = \
            program, mapping, key, file_path, name, error
        if not hasattr(program.field, "order"):
            raise error(f"{key}: the circuit declares no cyclotomic field")
        formal = mapping["formalization"]
        self.decl, self.module = formal["declarations"][0]["name"], formal["module"]
        self.field = Cyclotomic(program.field.order, program.field.modulus)
        if self.field.kind is None:
            raise error(f"{key}: the rule derives Φ_N = 0 for N a prime power or twice an odd prime, not "
                        f"{self.field.order}")
        try:
            self.map = Map(self.decl, values, self.field)
        except ComplexError as failure:
            raise error(f"{key}: {failure}") from None
        n = self.map.size
        if len(program.inputs) != 1 or len(program.input_names()) != n or len(program.outputs) != n:
            raise error(f"{key}: the program does not map {n} coordinates to {n}")
        self.gen = sympy.Symbol("gen")
        self.texts = {self.gen: self.map.gen}
        self.xs = [sympy.Symbol(f"x_{j:03d}") for j in range(n)]
        for j, s in enumerate(self.xs):
            self.texts[s] = f"x {j}"
        self.inverse = None
        if self.map.root is not None:
            self.inverse = sympy.Symbol("root")
            self.texts[self.inverse] = self.map.root[0]

    def reduce(self, difference):
        quotient, rest = sympy.div(sympy.Poly(sympy.expand(difference), self.gen),
                                   sympy.Poly(self.field.modulus_poly(self.gen), self.gen))
        return None if sympy.expand(rest.as_expr()) != 0 else sympy.expand(quotient.as_expr())

    def closing(self, difference):
        """The coefficients of `hroot` (root * z = 1) and `hcyc` (Φ_N(z) = 0) in a difference that vanishes."""
        cofactors, difference = {}, sympy.expand(difference)

        def add(name, value):
            cofactors[name] = sympy.expand(cofactors.get(name, 0) + value)
        if self.inverse is not None and self.inverse in difference.free_symbols:
            inverse = self.gen ** (self.field.order - 1)
            # root - z^(N-1) = z^(N-1) (root z - 1) - root (z^N - 1), and z^N - 1 is a multiple of Φ_N(z)
            substituted = sympy.expand(difference.subs(self.inverse, inverse))
            quotient, _ = sympy.div(sympy.Poly(difference - substituted, self.inverse),
                                    sympy.Poly(self.inverse - inverse, self.inverse))
            q = quotient.as_expr()
            add("hroot", q * inverse)
            add("hcyc", -q * self.inverse * self.reduce(self.gen * inverse - 1))
            difference = substituted
        found = self.reduce(difference)
        if found is None:
            return None
        add("hcyc", found)
        return {name: c for name, c in cofactors.items() if c != 0}

    def evaluate(self):
        F, values = self.field, {}
        for j, name in enumerate(self.program.input_names()):
            values[name] = self.xs[j]
        for name, c in self.program.constants.items():
            values[name] = (F.symbolic(F.reduce(list(c.coefficients)), self.gen) if name in self.program.elements
                            else sympy.Rational(c.numerator, c.denominator))
        for line in self.program.lines:
            if line.is_product:
                x, y = line.factors
                c = line.coefficient
                values[line.name] = sympy.Rational(c.numerator, c.denominator) * values[x] * values[y]
            elif line.is_fma:
                x, y, w = line.args
                values[line.name] = values[x] * values[y] + values[w]
            elif line.divides:
                raise self.error(f"{self.key}: the rule for cyclotomic constants has no divisions")
            else:
                values[line.name] = sum((sympy.Rational(c.numerator, c.denominator) * values[n]
                                         for c, n in line.terms), sympy.Integer(0))
        return [sympy.expand(values[n]) for n in self.program.outputs]

    def periodic(self):
        """Check the rows exactly and reduce every inverse power through one periodicity lemma."""
        for k, (value, coefficients) in enumerate(zip(self.evaluate(), self.map.rows)):
            expected = sum((self.field.symbolic(c, self.gen) * x
                            for c, x in zip(coefficients, self.xs)), sympy.Integer(0))
            if self.reduce(value - expected) is None:
                raise self.error(f"{self.key}: output {k} differs from the declared Fourier transform")
        return ["  all_goals ring"], {"hroot", "hcyc"}

    def periodic_lemmas(self):
        gen, F, mp = self.gen, self.field, self.map
        n = F.order
        root = mp.root[0]
        out = [f"  have hinv : {root} = z ^ {n - 1} := by",
               "    apply mul_right_cancel₀ (hprim.ne_zero (by decide))",
               f"    rw [hroot, ← pow_succ]","    exact hprim.pow_eq_one.symm",
               f"  have hperiod (a : ℕ) : {root} ^ a = z ^ (({n - 1} * a) % {n}) := by",
               "    rw [hinv, ← pow_mul, hprim.eq_orderOf, pow_mod_orderOf]"]
        simp = ["hperiod", "Nat.reduceMul", "Nat.reduceMod", "pow_zero", "pow_one"]
        lean_poly = _sibling("circuit_field_constants").lean_poly
        for j in range(2, n):
            small = F.power(j)
            coef = self.reduce(gen ** j - F.symbolic(small, gen))
            if coef == 0:
                continue
            out += [f"  have hz{j} : z ^ {j} = {element_text(small, 'z')} := by",
                    f"    linear_combination ({lean_poly(coef, self.texts)} : ℂ) * hcyc"]
            simp.append(f"hz{j}")
        return out, simp

    def closings(self):
        lean_poly = _sibling("circuit_field_constants").lean_poly
        wrap = _sibling("circuit_algebraic").wrap
        out, used, n = [], set(), self.map.size
        rows = [sum((self.map.lean_entry(r, i, self.gen, self.inverse) * self.xs[i] for i in range(n)),
                    sympy.Integer(0)) for r in range(n)]
        for k, (lhs, rhs) in enumerate(zip(self.evaluate(), rows)):
            found = self.closing(lhs - rhs)
            if found is None:
                raise self.error(f"{self.key}: output {k} ({self.program.outputs[k]}) differs from coordinate {k} of "
                                 f"{self.mapping['id']}")
            used |= set(found)
            terms = [f"({lean_poly(c, self.texts)}{'' if c.free_symbols else f' : {self.map.scalars}'}) * {name}"
                     for name, c in sorted(found.items())]
            if terms:
                out.append(wrap(f"  case «{k}» => linear_combination " + " + ".join(terms), 6))
        # an output whose two sides agree may be closed by the unfolding already, and `ring` closes any other
        out.append("  all_goals ring")
        return out, used

    def text(self):
        algebraic = _sibling("circuit_algebraic")
        program, F, mp, key = self.program, self.field, self.map, self.key
        periodic = not mp.generic and F.order >= 7
        closings, used = self.periodic() if periodic else self.closings()
        method = (f"reduces powers modulo {F.order} and rewrites them with the relation `Φ_{F.order} = 0`"
                  if periodic else f"closes each output with `linear_combination`, using the relation "
                  f"`Φ_{F.order} = 0`, with coefficients that the script computes")
        n, decl = mp.size, self.decl.removeprefix("Catalogue.")
        g = mp.gen
        value = f"`{mp.gen_value}`" if not mp.generic else f"the primitive {F.order}-th root of unity `q` of the map"
        lines = [f"import {self.module}", f"import {SUPPORT}", ""]
        lines.append(algebraic.wrap_doc(
            f"/-! The circuit {key} ({self.name}) computes the map {self.mapping['id']} ({self.mapping['name']}). Its "
            f"constants lie in the cyclotomic field `ℚ(ζ_{F.order})`, and the definition `program` transcribes the "
            f"circuit file `{self.file_path}` of the catalogue database line by line, with each constant "
            f"`element(f)` written as the polynomial f in {value}. The theorem `correct` compares its outputs with "
            f"`{decl}`, the catalogue's Lean definition of the map. The proof unfolds the definition and {method}.\n\nThis file is generated by `code/circuit_to_lean.py` from the circuit file: change "
            f"the circuit file and rerun the script rather than editing this file. -/"))
        lines += ["", "-- one list of simp arguments serves every output, and not every one needs all of them, and",
                  "-- `ring` closes the outputs whose sides agree without the relations",
                  "set_option linter.unusedSimpArgs false", "set_option linter.unusedTactic false",
                  "set_option linter.unreachableTactic false", "", f"namespace Circuits.{key}", "", "open Catalogue",
                  ""]
        if not mp.generic:
            lines += [f"/-- The primitive {F.order}-th root of unity of the circuit's constants. -/",
                      f"noncomputable abbrev z : ℂ := {mp.gen_value}", ""]
        lines.append(algebraic.wrap_doc(
            f"/-- The straight-line program of the circuit over `{mp.scalars}`. The inputs are the entries of `x`, each "
            f"constant is its polynomial in `{g}`, and each further `let` is one line of the circuit file. -/"))
        if mp.generic:
            lines.append(f"def program (F : Type*) [Field F] (q : F) (x : Fin {n} → F) : Fin {n} → F :=")
        else:
            lines.append(f"noncomputable def program (x : Fin {n} → ℂ) : Fin {n} → ℂ :=")
        for j, name in enumerate(program.input_names()):
            lines.append(f"  let {algebraic.lean_name(name)} := x {j}")
        for name, c in program.constants.items():
            text = (element_text(F.reduce(list(c.coefficients)), g) if name in program.elements
                    else algebraic._coefficient(c))
            lines.append(f"  let {algebraic.lean_name(name)} : {mp.scalars} := {text}")
        for line in program.lines:
            lines.append(algebraic.wrap(f"  let {algebraic.lean_name(line.name)} := {algebraic.line_text(line)}", 4))
        lines.append(algebraic.wrap("  ![" + ", ".join(algebraic.lean_name(o) for o in program.outputs) + "]", 4))
        lines.append("")
        if periodic:
            lines += ["set_option maxHeartbeats 8000000 in", "set_option maxRecDepth 4096 in"]
        if mp.generic:
            lines.append(algebraic.wrap_doc(
                f"/-- Let `F` be a field, `q` in `F` a primitive {F.order}-th root of unity, and `x` the coordinates "
                f"of an element in the basis of the map's input. Then output `k` of `program F q x` is coordinate "
                f"`k` of `{decl}` at that element. -/"))
            lines.append(f"theorem correct (F : Type*) [Field F] (q : F) (hq : IsPrimitiveRoot q {F.order}) "
                         f"(x : Fin {n} → F)")
            lines.append(f"    (k : Fin {n}) : program F q x k = {mp.statement} k := by")
            prim = "hq"
        else:
            lines.append(algebraic.wrap_doc(
                f"/-- Let `x` in `Fin {n} → ℂ` be the coordinates of an element in the basis of the map's input. Then "
                f"output `k` of `program x` is coordinate `k` of `{decl}` at that element. -/"))
            lines.append(f"theorem correct (x : Fin {n} → ℂ) (k : Fin {n}) :")
            lines.append(algebraic.wrap(f"    program x k = {mp.statement} k := by", 6))
            prim = "hprim"
        if "hcyc" in used:
            if not mp.generic:
                lines.append(f"  have hprim : IsPrimitiveRoot z {F.order} := {mp.primitive}")
            if F.kind[0] == "prime-power":
                p, a = F.kind[1], F.kind[2]
                source = (f"{prim}.geom_sum_eq_zero (by norm_num)" if a == 1 else
                          f"({prim}.pow (by norm_num) (show {F.order} = {p ** (a - 1)} * {p} by norm_num))"
                          f".geom_sum_eq_zero (by norm_num)")
            else:
                source = f"Circuits.Cyclotomic.geom_sum_neg_eq_zero (m := {F.kind[1]}) {prim} (by decide) (by norm_num)"
            lines.append(f"  have hcyc := {source}")
            lines.append("  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hcyc")
        if "hroot" in used:
            lines.append(f"  have hroot : {mp.root[0]} * {g} = 1 := {mp.root[1]}")
        if periodic:
            lemmas, simp = self.periodic_lemmas()
            lines += lemmas
            if n not in SUMS:
                rhs = f"f {n - 1}"
                for j in reversed(range(n - 1)):
                    rhs = f"f {j} + ({rhs})"
                lines += [f"  have enumerateInputs (f : Fin {n} → ℂ) :",
                          f"      (∑ i, f i) = {rhs} := by",
                          "    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]",
                          "    rfl"]
        lines.append("  simp only [program]")
        lines.append("  fin_cases k")
        lines.append("  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]")
        for unfold in mp.unfold:
            lines.append(algebraic.wrap_list("  all_goals conv_rhs => simp only [", unfold, "]", 4))
        if periodic:
            lines.append(algebraic.wrap_list("  all_goals conv_rhs => simp only [", simp, "]", 4))
        lines += closings
        lines += ["", f"end Circuits.{key}", ""]
        return "\n".join(lines)


def module_text(db, record, directory, error=ComplexError):
    """The Lean module of one circuit record whose program declares a cyclotomic field."""
    directory = Path(directory)
    if sympy is None:
        raise error(f"{record['id']}: the rule for cyclotomic constants needs the Python package sympy")
    program = db.checker.parse((directory / record["file"]).read_text(encoding="utf-8"))
    algorithm = db.find("algorithm", record["algorithm"])
    mapping = db.find("map", algorithm["map"])
    values = {**(algorithm.get("parameters") or {}), **(record.get("parameters") or {})}
    return Proof(db.checker, program, mapping, values, record["id"], f"circuits/{directory.name}/{record['file']}",
                 record["name"], error).text()


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("circuit", type=Path)
    parser.add_argument("--map", required=True)
    parser.add_argument("--parameter", action="append", default=[])
    parser.add_argument("--key", default="C000000")
    parser.add_argument("--name", default="Circuit")
    parser.add_argument("--database", type=Path, default=ROOT.parent / "database")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    checker = _sibling("circuit_algebraic").load_checker(args.database)
    program = checker.parse(args.circuit.read_text(encoding="utf-8"))
    mapping = next((yaml.safe_load(p.read_text(encoding="utf-8")) for p in sorted((args.database / "maps").glob("*/map.yml"))
                    if re.search(rf"^id: {re.escape(args.map)}\s*$", p.read_text(encoding="utf-8"), re.M)), None)
    if mapping is None:
        sys.exit(f"the database has no map {args.map}")
    try:
        text = Proof(checker, program, mapping, dict(i.split("=", 1) for i in args.parameter), args.key,
                     args.circuit.name, args.name).text()
    except ComplexError as failure:
        sys.exit(str(failure))
    if args.output:
        args.output.write_text(text, encoding="utf-8")
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
