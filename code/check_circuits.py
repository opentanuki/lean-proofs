#!/usr/bin/env python3
"""Check that the program of each circuit module is the circuit file of its record, line by line.

Each circuit record of the catalogue database, circuits/<slug>/circuit.yml, names a circuit file in
the circuit-text format, and the module circuits/Circuits/<ID>.lean of this repository transcribes
it as the Lean definition `program`, one `let` for each input coordinate, constant, and line. This
script reads that definition back from the module source and prints it as circuit text again. A
`let` that reads coordinate j of an input vector becomes a name of an input line, a `let` with a
type ascription becomes a constant line, the final vector becomes the output line, and every other
`let` becomes one assignment. Coefficients written with inverses `⅟p` become fractions in their one
spelling of the circuit-text format, and `x * y + w` becomes `fma(x, y, w)`. A real constant of a
module for a circuit with algebraic constants, `constant c = root(p, a)`, is compared by its name
and by its value: the value of the module's expression, such as `Real.cos (Real.pi / 8)`, must lie
in the isolating interval around a, and p must vanish there exactly. Indexed transcriptions of long regular programs
are expanded to their ordered assignments before comparison.

The printed text must equal the circuit file once comments, blank lines, and spaces are removed,
and the names must agree after `«name»` becomes `name`. The script shares no code with
code/circuit_to_lean.py, which writes the modules, so that it checks the transcription
independently of the generator. It fails when a circuit has no module, when a module's program
differs from its circuit file, or when a module belongs to no circuit.

    python3 code/check_circuits.py                    # the database checkout beside this one
    python3 code/check_circuits.py --database PATH
"""

import argparse
import importlib.util
from functools import lru_cache
import re
import sys
from fractions import Fraction
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]
MODULES = ROOT / "circuits" / "Circuits"
# tokens of the circuit-text format, after which spaces carry no meaning
TEXT_TOKEN = re.compile(r"\s*(?:([A-Za-z][A-Za-z0-9_]*)|([0-9]+)|([-+*/=(),]))")
# tokens of the Lean expressions in a `program` definition
LEAN_TOKEN = re.compile(r"\s*(?:«([^»]+)»|⅟\((\d+) : \w+\)|([A-Za-z_][A-Za-z0-9_']*)|(\d+)|(\S))")


class Mismatch(Exception):
    """A module whose program cannot be read back or differs from its circuit file."""


def text_tokens(line):
    out, position = [], 0
    while position < len(line):
        found = TEXT_TOKEN.match(line, position)
        if not found or found.end() == position:
            if line[position:].strip():
                raise Mismatch(f"cannot read {line!r}")
            break
        out.append(next(g for g in found.groups() if g is not None))
        position = found.end()
    return out


# the expressions for the real constants of the last module read, by name, which compare checks against the circuit file
REAL_VALUES = {}
ROOTS = {}


def circuit_lines(text):
    """The lines of a circuit file without comments and blank lines, each as its list of tokens. An algebraic
    constant, `constant c = root(p, a)`, reads as `constant c = real`, as the module prints it, and its polynomial
    and approximation are kept in ROOTS for compare."""
    out = []
    ROOTS.clear()
    for line in text.split("\n"):
        if not line.strip() or line.strip().startswith("#"):
            continue
        algebraic = re.fullmatch(r"constant\s+(\w+)\s*=\s*root\((.*),\s*([-0-9.eE]+)\)\s*", line.strip())
        if algebraic:
            ROOTS[algebraic[1]] = (algebraic[2], algebraic[3])
        out.append(text_tokens(f"constant {algebraic[1]} = real" if algebraic else line))
    return out


@lru_cache(maxsize=1)
def root_checker():
    path = Path(__file__).with_name("check_root_values.py")
    spec = importlib.util.spec_from_file_location("check_root_values", path)
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    return checker


def check_real_constants():
    """Check the polynomial identities and their isolating intervals over the rationals."""
    if ROOTS:
        try:
            root_checker().check(REAL_VALUES, ROOTS)
        except (ArithmeticError, ValueError, SyntaxError) as error:
            raise Mismatch(f"cannot verify the real constants: {error}") from None


def lean_tokens(text):
    """Tokens of a Lean expression: ("name", n), ("int", k), ("inv", p), or ("op", c)."""
    out, position = [], 0
    while position < len(text):
        found = LEAN_TOKEN.match(text, position)
        if not found or found.end() == position:
            if text[position:].strip():
                raise Mismatch(f"cannot read the Lean expression {text!r}")
            break
        quoted, inverse, name, number, op = found.groups()
        if quoted is not None or name is not None:
            out.append(("name", quoted if quoted is not None else name))
        elif inverse is not None:
            out.append(("inv", int(inverse)))
        elif number is not None:
            out.append(("int", int(number)))
        else:
            out.append(("op", op))
        position = found.end()
    return out


def split_terms(tokens):
    """A sum of products as signed terms, each a list of factors, splitting at + and - outside parentheses."""
    terms, current, sign, depth = [], [], 1, 0
    for token in tokens:
        depth += {("op", "("): 1, ("op", ")"): -1}.get(token, 0)
        if depth == 0 and token in (("op", "+"), ("op", "-")):
            if current:
                terms.append((sign, current))
                current, sign = [], 1 if token[1] == "+" else -1
            elif not terms and token[1] == "-" and sign == 1:
                sign = -1
            else:
                raise Mismatch("a sign stands where a term should")
            continue
        current.append(token)
    if not current:
        raise Mismatch("a sum ends with a sign")
    terms.append((sign, current))
    return terms


def product_of(factors):
    """A product of an integer, powers of inverses ⅟p, and names, as (coefficient, names)."""
    coefficient, names, k = Fraction(1), [], 0
    while k < len(factors):
        kind, value = factors[k]
        if kind == "int":
            coefficient *= value
        elif kind == "inv":
            power = 1
            if k + 2 < len(factors) and factors[k + 1] == ("op", "^") and factors[k + 2][0] == "int":
                power, k = factors[k + 2][1], k + 2
            coefficient /= value ** power
        elif kind == "name":
            names.append(value)
        else:
            raise Mismatch(f"unexpected {value!r} in a product")
        k += 1
        # a division by a positive integer, as the modules over the real numbers write a coefficient 1/q
        while k + 1 < len(factors) and factors[k] == ("op", "/") and factors[k + 1][0] == "int":
            coefficient /= factors[k + 1][1]
            k += 2
        if k < len(factors):
            if factors[k] != ("op", "*"):
                raise Mismatch(f"expected * in a product, found {factors[k][1]!r}")
            k += 1
            if k == len(factors):
                raise Mismatch("a product ends with *")
    return coefficient, names


def fraction_text(c):
    return str(c.numerator) if c.denominator == 1 else f"{c.numerator}/{c.denominator}"


def term_text(c, name):
    """The one spelling of the term c * name of a combination: name, n*name, name/q, or p/q*name."""
    if c == 1:
        return name
    if c.numerator == 1:
        return f"{name}/{c.denominator}"
    return f"{fraction_text(c)}*{name}"


def assignment_text(name, expression):
    """One `let name := expression` of a program as a line of circuit text."""
    tokens = lean_tokens(expression)
    kinds = [kind for kind, _ in tokens]
    if kinds == ["name", "op", "name"] and tokens[1] == ("op", "/"):
        return f"{name} = {tokens[0][1]} / {tokens[2][1]}"
    if tokens[:2] == [("int", 1), ("op", "/")] and kinds == ["int", "op", "name"]:
        return f"{name} = 1 / {tokens[2][1]}"
    if tokens[:2] == [("op", "-"), ("op", "(")] and tokens[-1] == ("op", ")"):
        coefficient, names = product_of(tokens[2:-1])
        if len(names) != 2:
            raise Mismatch(f"{name}: a negated expression that is not a product")
        return f"{name} = -{'' if coefficient == 1 else fraction_text(coefficient) + '*'}{names[0]}*{names[1]}"
    terms = [(sign, *product_of(factors)) for sign, factors in split_terms(tokens)]
    if len(terms) == 2 and terms[0][0] == terms[1][0] == 1 and len(terms[0][2]) == 2 and len(terms[1][2]) == 1 \
            and terms[0][1] == terms[1][1] == 1:
        x, y = terms[0][2]
        return f"{name} = fma({x}, {y}, {terms[1][2][0]})"
    if len(terms) == 1 and len(terms[0][2]) == 2:
        sign, coefficient, (x, y) = terms[0]
        prefix = ("-" if sign < 0 else "") + ("" if coefficient == 1 else fraction_text(coefficient) + "*")
        return f"{name} = {prefix}{x}*{y}"
    out = []
    for k, (sign, coefficient, names) in enumerate(terms):
        if len(names) != 1:
            raise Mismatch(f"{name}: a term of a combination with {len(names)} names")
        spelled = term_text(coefficient, names[0])
        out.append(("-" if sign < 0 else "") + spelled if k == 0 else (" - " if sign < 0 else " + ") + spelled)
    return f"{name} = {''.join(out)}"


def check_program_boundary(source, matched):
    """A wrapped output must end before another top-level Lean declaration."""
    declarations = re.findall(r"^(?:(?:private|protected|noncomputable) )*def program\b", source, re.M)
    if len(declarations) != 1:
        raise Mismatch("the module must have exactly one definition of program")
    tail = source[matched.end():]
    while tail:
        comment = re.match(r"(?:[ \t]*\n|--[^\n]*(?:\n|\Z)|/-.*?-/[ \t]*(?:\n|\Z))", tail, re.S)
        if not comment:
            break
        tail = tail[comment.end():]
    if tail and not re.match(r"(?:private|set_option|theorem|lemma|def|noncomputable|end|open|local)\s", tail):
        raise Mismatch("unexpected continuation after the program")


def program_text(source, field_constants=None, field_type=None):
    """The circuit text of the `program` definition in a module's source."""
    found = re.search(r"^(?:noncomputable )?def program (?P<binders>.*?):\s*Fin (?:\d+|\([^()]*\)) → \w+ :=\n"
                      r"(?P<body>(?:  [^\n]*\n)+)", source, re.M | re.S)
    if not found:
        raise Mismatch("the module has no definition `program`")
    check_program_boundary(source, found)
    vectors = re.findall(r"\(([\w ]+) : Fin (\d+) → \w+\)", found["binders"])
    order = [(v, int(size)) for names, size in vectors for v in names.split()]
    body = found["body"]
    # join wrapped lines, which continue with deeper indentation
    statements = re.split(r"\n(?=  \S)", body.rstrip("\n"))
    statements = [re.sub(r"\s*\n\s+", " ", s.strip()) for s in statements]
    inputs = {v: [] for v, _ in order}
    constants, assignments = [], []
    reals = REAL_VALUES
    reals.clear()
    for statement in statements[:-1]:
        let = re.fullmatch(r"let (?:«([^»]+)»|(\S+))(?: : (\w+))? := (.+)", statement)
        if not let:
            raise Mismatch(f"cannot read the statement {statement!r}")
        name, ascription, expression = let[1] or let[2], let[3], let[4]
        coordinate = re.fullmatch(r"(\w+) (\d+)", expression)
        if ascription is None and coordinate and coordinate[1] in inputs:
            vector, index = coordinate[1], int(coordinate[2])
            if index != len(inputs[vector]) or constants or assignments:
                raise Mismatch(f"{name} reads coordinate {index} of {vector} out of order")
            inputs[vector].append(name)
        elif ascription is not None:
            if assignments:
                raise Mismatch(f"the constant {name} follows an assignment")
            if field_constants is not None and ascription == field_type:
                field_constants[name] = expression
                constants.append(f"constant {name} = field_element")
                continue
            try:
                value = product_of(lean_tokens(expression))
            except Mismatch:
                value = None
            if value is None or value[1]:
                if ascription != "ℝ":
                    raise Mismatch(f"the constant {name} depends on {value[1] if value else expression}")
                # a real constant: its value, computed from the Lean expression, is compared with the algebraic
                # constant of the circuit file
                reals[name] = expression
                constants.append(f"constant {name} = real")
            else:
                constants.append(f"constant {name} = {fraction_text(value[0])}")
                reals[name] = value[0]
        else:
            assignments.append(assignment_text(name, expression))
    last = re.fullmatch(r"!\[(.*)\]", statements[-1])
    if not last:
        raise Mismatch("the program does not end with the vector of its outputs")
    outputs = [re.sub(r"^«(.*)»$", r"\1", o.strip()) for o in last[1].split(",")]
    for vector, size in order:
        if len(inputs[vector]) != size:
            raise Mismatch(f"{vector} has {size} coordinates, and the program reads {len(inputs[vector])}")
    lines = [f"input {' '.join(inputs[v])}" for v, _ in order] + constants
    lines.append(f"output {' '.join(outputs)}")
    return lines + assignments


def circuits(database):
    """Every circuit record of a database checkout with its directory."""
    found = [(yaml.safe_load(path.read_text(encoding="utf-8")), path.parent)
             for path in sorted((database / "circuits").glob("*/circuit.yml"))]
    return sorted(found, key=lambda item: item[0]["id"])


def compare_cyclotomic(source, text, checker):
    """Check the root, constants, and straight-line program of a fixed complex circuit."""
    program = checker.parse(text)
    if not isinstance(program.field, checker.CyclotomicField):
        raise Mismatch("the circuit has no cyclotomic field")
    field = program.field
    root = "Complex.I" if field.order == 4 else f"Complex.exp (2 * Real.pi * Complex.I / {field.order})"
    declarations = re.findall(r"^noncomputable abbrev z : ℂ := (.+)$", source, re.M)
    if not declarations and "def program (F : Type*) [Field F]" in source:
        n, m = len(program.input_names()), len(program.outputs)
        signature = f"def program (F : Type*) [Field F] (q : F) (x : Fin {n} → F) : Fin {m} → F :="
        theorem = (f"theorem correct (F : Type*) [Field F] (q : F) (hq : IsPrimitiveRoot q {field.order}) "
                   f"(x : Fin {n} → F) (k : Fin {m}) : program F q x k = ")
        if signature not in source.splitlines() or theorem not in " ".join(source.split()):
            raise Mismatch(f"the field program must use a primitive root of order {field.order}")
        return compare_field_program(source, program, checker, "F", "q")
    if declarations != [root]:
        raise Mismatch(f"the complex generator is not the declared primitive root of order {field.order}")

    return compare_field_program(source, program, checker, "ℂ", "z")


def compare_finite_field(source, text, checker):
    """Check the field alias and its root against the circuit's finite-field declaration."""
    program = checker.parse(text)
    if not isinstance(program.field, checker.FiniteField):
        raise Mismatch("the circuit has no finite field")
    modulus = r"\((.+) : Polynomial \(ZMod (\d+)\)\)"
    aliases = re.findall(r"^abbrev F : Type := AdjoinRoot " + modulus + "$", source, re.M)
    roots = re.findall(r"^noncomputable abbrev gen : F := AdjoinRoot.root " + modulus + "$", source, re.M)
    if len(aliases) != 1 or aliases != roots:
        raise Mismatch("the module does not declare the root of its field's defining polynomial")
    polynomial, prime = aliases[0]
    try:
        field = checker.finite_field(int(prime), polynomial.replace("X", "x").replace("Polynomial.", ""))
    except (ValueError, checker.TooLarge) as error:
        raise Mismatch(f"cannot read the field's defining polynomial: {error}") from error
    if field.characteristic != program.field.characteristic or field.modulus != program.field.modulus:
        raise Mismatch("the module's field differs from the circuit's field")
    return compare_field_program(source, program, checker, "F", "gen")


def compare_field_program(source, program, checker, field_type, generator):
    """Check the ordered gates and the field values of the constants independently of the proof generator."""
    field = program.field
    constants = {}
    printed = [text_tokens(line) for line in program_text(source, constants, field_type)]
    original = [text_tokens(f"input {' '.join(group)}") for group in program.inputs]
    original.extend(text_tokens(f"constant {name} = field_element") for name in program.constants)
    original.append(text_tokens(f"output {' '.join(program.outputs)}"))
    original.extend(text_tokens(line.text) for line in program.lines)
    if printed != original:
        raise Mismatch("the field program's inputs, output order, constants, or assignments differ")

    for name, value in program.constants.items():
        expected = value.coefficients if name in program.elements else (value,)
        try:
            actual = checker.polynomial(constants[name], [generator])
        except (ValueError, checker.TooLarge) as error:
            raise Mismatch(f"cannot read the field constant {name}: {error}") from error
        difference = list(expected)
        difference.extend(Fraction(0) for _ in range(1 + max(map(len, actual), default=0) - len(difference)))
        for monomial, coefficient in actual.items():
            difference[len(monomial)] -= coefficient
        while len(difference) >= len(field.modulus):
            leading = difference.pop()
            offset = len(difference) - len(field.modulus) + 1
            for k, coefficient in enumerate(field.modulus[:-1]):
                difference[offset + k] -= leading * coefficient
        if field.characteristic:
            try:
                difference = [c.numerator * pow(c.denominator, -1, field.characteristic) % field.characteristic
                              for c in map(Fraction, difference)]
            except ValueError as error:
                raise Mismatch(f"constant {name} has a noninvertible denominator") from error
        if any(difference):
            raise Mismatch(f"constant {name} differs in the declared field")
    return len(original) + 1


def compare_scalar_program(source, text):
    """Check a scalar program, expanding indexed forms before comparing every line."""
    original = circuit_lines(text)
    addition = re.search(
        r"^def program \((\w+) : Type\*\) \[CommRing \1\] \(u v : Fin ([1-9][0-9]*) → \1\) : Fin \2 → \1 :=\n"
        r"  fun k => u k \+ v k\n(?:\n|$)", source, re.M)
    if addition:
        check_program_boundary(source, addition)
        width = int(addition[2])
        if len(original) != width + 3 or [line[0] for line in original[:3]] != ["input", "input", "output"]:
            raise Mismatch("the circuit has no coordinate-wise addition layout")
        left, right, outputs = (line[1:] for line in original[:3])
        if any(len(group) != width for group in (left, right, outputs)):
            raise Mismatch("the coordinate-wise addition widths differ")
        for index, (a, b, o, assignment) in enumerate(zip(left, right, outputs, original[3:])):
            if assignment not in ([o, "=", a, "+", b], [o, "=", b, "+", a]):
                raise Mismatch(f"output {index} does not add the corresponding inputs")
        return len(original)
    if re.search(r"^private def jpegIndex ", source, re.M):
        spec = importlib.util.spec_from_file_location("check_indexed_jpeg", Path(__file__).with_name("check_indexed_jpeg.py"))
        expander = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(expander)
        REAL_VALUES.clear()
        lines = expander.expand(source, REAL_VALUES)
        if lines is None:
            raise Mismatch("the indexed cosine program has an unrecognized form")
        for count, line in enumerate(lines, 1):
            if count > len(original) or text_tokens(line) != original[count - 1]:
                raise Mismatch(f"indexed line {count} differs from the circuit file")
        if count != len(original):
            raise Mismatch(f"the indexed program has {count} lines, and the circuit file has {len(original)}")
        check_real_constants()
        return count
    loop_table = re.search(r"^private def wireRows ", source, re.M)
    cayley = re.search(r"^private def (?:negativeRows|squareSign|squareSum) ", source, re.M)
    clifford = re.search(r"^private def bladeSign ", source, re.M)
    nichols = re.search(r"^private def signedRows ", source, re.M)
    if loop_table or cayley or clifford or nichols or re.search(r"^def program .*:=\n  fun k =>\n", source, re.M):
        # An indexed program occupies one contiguous indented block. A blank line
        # followed by a continuation must not hide an extra summand from the reader.
        block = re.search(r"^def program [^\n]*:=\n(?:[ \t]+\S[^\n]*\n)+"
                          r"(?=\n(?:--|/-|private |set_option |theorem |end |\Z)|\Z)", source, re.M)
        if block is None or len(re.findall(r"^def program\b", source, re.M)) != 1:
            raise Mismatch("the indexed program has an unexpected declaration boundary")
        check_program_boundary(source, block)
        name = ("check_indexed_loops" if loop_table else "check_indexed_cayley" if cayley else
                "check_indexed_clifford" if clifford else "check_indexed_nichols" if nichols else
                "check_indexed_residue")
        spec = importlib.util.spec_from_file_location(name, Path(__file__).with_name(name + ".py"))
        expander = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(expander)
        indexed = expander.expand(source)
        if indexed is None:
            raise Mismatch("the program does not have a recognized indexed form")
        count = 0
        for count, line in enumerate(indexed, 1):
            if count > len(original) or text_tokens(line) != original[count - 1]:
                raise Mismatch(f"indexed line {count} differs from the circuit file")
        if count != len(original):
            raise Mismatch(f"the indexed program has {count} lines, and the circuit file has {len(original)}")
        return count
    printed = [text_tokens(line) for line in program_text(source)]
    check_real_constants()
    for k, (a, b) in enumerate(zip(printed, original), 1):
        if a != b:
            raise Mismatch(f"line {k} of the program reads {' '.join(a)!r}, and the circuit file has {' '.join(b)!r}")
    if len(printed) != len(original):
        raise Mismatch(f"the program has {len(printed)} lines, and the circuit file has {len(original)}")
    return len(original)


def compare(record, directory, modules):
    """Read a circuit's module back and compare it with its circuit file, raising Mismatch at the first difference."""
    module = modules / f"{record['id']}.lean"
    if not module.is_file():
        raise Mismatch("has no module")
    source = module.read_text(encoding="utf-8")
    text = (directory / record["file"]).read_text(encoding="utf-8")
    field = re.search(r"^field[ \t]+(Q|GF)[ \t]*\(", text, re.M)
    if field:
        tool = directory.parents[1] / "tools" / "circuits.py"
        spec = importlib.util.spec_from_file_location("database_circuits", tool)
        checker = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(checker)
        compare_field = compare_cyclotomic if field[1] == "Q" else compare_finite_field
        return compare_field(source, text, checker)
    return compare_scalar_program(source, text)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--database", type=Path, default=ROOT.parent / "database",
                        help="checkout of the catalogue database (default: the one beside this repository)")
    parser.add_argument("--modules", type=Path, default=MODULES,
                        help="directory of the circuit modules (default: circuits/Circuits of this repository)")
    args = parser.parse_args()
    failures, lines, records = [], 0, circuits(args.database.resolve())
    for record, directory in records:
        try:
            lines += compare(record, directory, args.modules)
        except Mismatch as error:
            failures.append(f"{record['id']}: {error}")
    known = {record["id"] for record, _ in records}
    for path in sorted(args.modules.glob("C*.lean")):
        if re.fullmatch(r"C\d{6}", path.stem) and path.stem not in known:
            failures.append(f"{path.stem}: the module belongs to no circuit")
    for message in failures:
        print(f"check_circuits: {message}", file=sys.stderr)
    if failures:
        return 1
    print(f"All {len(records)} circuit programs equal their circuit files, {lines} lines in all.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
