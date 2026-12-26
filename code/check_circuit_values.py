#!/usr/bin/env python3
"""Evaluate the program of each circuit module in Lean and compare it with the database's exact evaluator.

For each circuit record of the catalogue database, the module circuits/Circuits/<ID>.lean of this
repository defines its program as the Lean function `Circuits.<ID>.program`. This script draws
random rational input points, a few for each circuit, and writes Lean files that import the
modules, thirty circuits to a file, and print the outputs of every program at its points over the
rational numbers with `#eval`. It runs Lean on these files and compares each printed output with
the value that the database computes at the same point. The database's value comes from `rational_values` of its
tools/circuits.py, which evaluates the program exactly as rational functions of the inputs, and
the script evaluates these functions at the point.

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


def points_for(checker, program, count, rng):
    """Random points at which every divisor and every output of the program is defined and nonzero where it divides,
    with the database's values of the outputs there. A program with algebraic constants has real values, which the
    check does not evaluate, and receives no points."""
    if getattr(program, "algebraic", None):
        return []
    wires = checker.rational_values(program)
    divisors = [line.args[-1] for line in program.lines if line.divides]
    size = len(program.input_names())
    found = []
    for _ in range(100 * count):
        if len(found) == count:
            break
        point = draw(rng, size)
        if any(fraction_at(wires[name], point) in (None, 0) for name in divisors):
            continue
        values = [fraction_at(wires[name], point) for name in program.outputs]
        if None in values:
            continue
        found.append((point, values))
    if len(found) < count:
        raise ValueError("no point avoids the zeros of the divisors")
    return found


def lean_rational(c):
    return f"({c.numerator} : ℚ)" if c.denominator == 1 else f"({c.numerator} / {c.denominator} : ℚ)"


def lean_vectors(program, point):
    out, k = [], 0
    for group in program.inputs:
        out.append("![" + ", ".join(lean_rational(c) for c in point[k:k + len(group)]) + "]")
        k += len(group)
    return " ".join(out)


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
    args = parser.parse_args()
    database = args.database.resolve()
    checker = load_checker(database)
    rng = random.Random(args.seed)
    records = [(yaml.safe_load(path.read_text(encoding="utf-8")), path.parent)
               for path in sorted((database / "circuits").glob("*/circuit.yml"))]
    failures, expected, primes, batches, skipped = [], {}, set(), [], 0
    for record, directory in sorted(records, key=lambda item: item[0]["id"]):
        key = record["id"]
        module = MODULES / f"{key}.lean"
        if not module.is_file():
            failures.append(f"{key}: has no module")
            continue
        source = module.read_text(encoding="utf-8")
        if re.search(r"^noncomputable def program", source, re.M):
            # a program over the real numbers with algebraic constants has no exact rational values
            skipped += 1
            continue
        primes |= {int(p) for p in re.findall(r"\[Invertible \((\d+) : \w+\)\]", source)}
        program = checker.parse((directory / record["file"]).read_text(encoding="utf-8"))
        try:
            found = points_for(checker, program, args.points, rng)
        except (ValueError, checker.TooLarge) as error:
            failures.append(f"{key}: {error}")
            continue
        if not batches or len(batches[-1][0]) == args.batch:
            batches.append(([], []))
        batches[-1][0].append(f"import Circuits.{key}")
        for k, (point, values) in enumerate(found):
            expected[(key, k)] = values
            batches[-1][1].append(f'#eval IO.println s!"{key} {k} {{List.ofFn '
                                  f'(Circuits.{key}.program ℚ {lean_vectors(program, point)})}}"')
    instances = [f"instance : Invertible ({p} : ℚ) := invertibleOfNonzero (by norm_num)" for p in sorted(primes)]
    printed, texts = {}, []
    with tempfile.TemporaryDirectory() as folder:
        for number, (imports, evals) in enumerate(batches):
            text = "\n".join(imports + [""] + instances + [""] + evals) + "\n"
            texts.append(text)
            path = Path(folder) / f"CircuitValues{number}.lean"
            path.write_text(text, encoding="utf-8")
            run = subprocess.run([*shlex.split(args.lean), str(path)], cwd=ROOT, capture_output=True, text=True)
            printed |= {(key, int(k)): parse_list(values) for key, k, values in RESULT.findall(run.stdout)}
            if run.returncode != 0:
                failures.append(f"Lean failed on batch {number}:\n" + (run.stdout + run.stderr)[-4000:])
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
    circuits = len({key for key, _ in expected})
    note = f" Skipped {skipped} circuits over the real numbers with algebraic constants." if skipped else ""
    print(f"{agree} of {len(expected)} points agree, over {circuits} circuits.{note}")
    return int(bool(failures))


if __name__ == "__main__":
    sys.exit(main())
