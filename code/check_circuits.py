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
at the approximation a, and p must vanish there.

The printed text must equal the circuit file once comments, blank lines, and spaces are removed,
and the names must agree after `«name»` becomes `name`. The script shares no code with
code/circuit_to_lean.py, which writes the modules, so that it checks the transcription
independently of the generator. It fails when a circuit has no module, when a module's program
differs from its circuit file, or when a module belongs to no circuit.

    python3 code/check_circuits.py                    # the database checkout beside this one
    python3 code/check_circuits.py --database PATH
"""

import argparse
import math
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


# the values of the real constants of the last module read, by name, which compare checks against the circuit file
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
            ROOTS[algebraic[1]] = (algebraic[2], float(algebraic[3]))
        out.append(text_tokens(f"constant {algebraic[1]} = real" if algebraic else line))
    return out


REAL_TOKEN = re.compile(r"\s*(?:(Real\.cos|Real\.sin|Real\.sqrt|Real\.pi|π)|([A-Za-z_][\w']*)|(\d+(?:\.\d+)?)|(⁻¹)|(\S))")


def real_value(text, names):
    """The value of a Lean expression for a real constant: numerals, earlier constants, `Real.pi`, `Real.cos`,
    `Real.sin`, `Real.sqrt`, `+`, `-`, `*`, `/`, `^`, `⁻¹`, and parentheses."""
    tokens, position = [], 0
    while position < len(text):
        found = REAL_TOKEN.match(text, position)
        if not found or found.end() == position:
            break
        tokens.append(next((i, g) for i, g in enumerate(found.groups()) if g is not None))
        position = found.end()
    k = [0]

    def peek():
        return tokens[k[0]] if k[0] < len(tokens) else (None, None)

    def take():
        k[0] += 1
        return tokens[k[0] - 1]

    def atom():
        kind, value = take()
        if kind == 0:
            if value in ("Real.pi", "π"):
                return math.pi
            argument = atom()
            return {"Real.cos": math.cos, "Real.sin": math.sin, "Real.sqrt": math.sqrt}[value](argument)
        if kind == 1:
            if value not in names:
                raise Mismatch(f"the real constant uses the unknown name {value}")
            return names[value]
        if kind == 2:
            return float(value)
        if value == "(":
            v = expression()
            if take() != (4, ")"):
                raise Mismatch("unbalanced parentheses in a real constant")
            return v
        if value == "-":
            return -atom()
        raise Mismatch(f"cannot read the real constant {text!r}")

    def power():
        v = atom()
        while True:
            if peek() == (3, "⁻¹"):
                take()
                v = 1 / v
            elif peek() == (4, "^"):
                take()
                v = v ** atom()
            else:
                return v

    def product():
        v = power()
        while peek() in ((4, "*"), (4, "/")):
            op = take()[1]
            w = power()
            v = v * w if op == "*" else v / w
        return v

    def expression():
        v = -product() if peek() == (4, "-") and take() else product()
        while peek() in ((4, "+"), (4, "-")):
            op = take()[1]
            w = product()
            v = v + w if op == "+" else v - w
        return v

    value = expression()
    if k[0] != len(tokens):
        raise Mismatch(f"cannot read the real constant {text!r}")
    return value


def check_real_constants():
    """Each real constant of the module lies at the approximation of the circuit file's algebraic constant, and its
    polynomial, with the earlier constants at their values, vanishes there."""
    for name, (poly, approximation) in ROOTS.items():
        if name not in REAL_VALUES:
            raise Mismatch(f"the module has no real constant {name}")
        value = REAL_VALUES[name]
        if abs(value - approximation) > 1e-9 * max(1.0, abs(approximation)):
            raise Mismatch(f"the constant {name} is {value} in the module and about {approximation} in the circuit file")
        names = dict(REAL_VALUES)
        expression = poly.replace("^", "**")
        try:
            residual = eval(expression, {"__builtins__": {}}, names)
        except Exception as error:
            raise Mismatch(f"cannot evaluate the polynomial of the constant {name}: {error}") from None
        if abs(residual) > 1e-8:
            raise Mismatch(f"the polynomial of the constant {name} does not vanish at its value in the module")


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


def program_text(source):
    """The circuit text of the `program` definition in a module's source."""
    found = re.search(r"^(?:noncomputable )?def program (?P<binders>.*?):\s*Fin (?:\d+|\([^()]*\)) → \w+ :=\n"
                      r"(?P<body>(?:  [^\n]*\n)+)", source, re.M | re.S)
    if not found:
        raise Mismatch("the module has no definition `program`")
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
            try:
                value = product_of(lean_tokens(expression))
            except Mismatch:
                value = None
            if value is None or value[1]:
                if ascription != "ℝ":
                    raise Mismatch(f"the constant {name} depends on {value[1] if value else expression}")
                # a real constant: its value, computed from the Lean expression, is compared with the algebraic
                # constant of the circuit file
                reals[name] = real_value(expression, reals)
                constants.append(f"constant {name} = real")
            else:
                constants.append(f"constant {name} = {fraction_text(value[0])}")
                reals[name] = float(value[0])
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


def compare(record, directory, modules):
    """Read a circuit's module back and compare it with its circuit file, raising Mismatch at the first difference."""
    module = modules / f"{record['id']}.lean"
    if not module.is_file():
        raise Mismatch("has no module")
    printed = [text_tokens(line) for line in program_text(module.read_text(encoding="utf-8"))]
    original = circuit_lines((directory / record["file"]).read_text(encoding="utf-8"))
    check_real_constants()
    for k, (a, b) in enumerate(zip(printed, original), 1):
        if a != b:
            raise Mismatch(f"line {k} of the program reads {' '.join(a)!r}, and the circuit file has {' '.join(b)!r}")
    if len(printed) != len(original):
        raise Mismatch(f"the program has {len(printed)} lines, and the circuit file has {len(original)}")
    return len(original)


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
