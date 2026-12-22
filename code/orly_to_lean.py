#!/usr/bin/env python3
"""Convert an Orly sparse JSON scheme to a Lean matrix multiplication certificate."""

import argparse
import json
from fractions import Fraction
from pathlib import Path


def read_factor(factor, size, label):
    indices = factor["i"]
    scalars = factor["c"]
    if not isinstance(indices, list) or not isinstance(scalars, list) or len(indices) != len(scalars):
        raise ValueError(f"{label} must contain equally long index and coefficient lists")
    entries = []
    for index, scalar in zip(indices, scalars):
        if type(index) is not int or not 0 <= index < size:
            raise ValueError(f"{label} has index {index!r} outside [0, {size})")
        if type(scalar) not in (int, str):
            raise ValueError(f"{label} requires integer coefficients or exact rational strings")
        entries.append((index, Fraction(scalar)))
    return entries


def read_scheme(path):
    record = json.loads(path.read_text(encoding="utf-8"))
    dimensions = record["n"]
    if (not isinstance(dimensions, list) or len(dimensions) != 3
            or any(type(d) is not int or d <= 0 for d in dimensions)):
        raise ValueError("n must be a list of three positive integer dimensions")
    rows, inner, cols = dimensions
    count = record["m"]
    if type(count) is not int or count < 0:
        raise ValueError("m must be a nonnegative integer term count")

    modes = []
    for key, size in [("u_sparse", rows * inner), ("v_sparse", inner * cols), ("w_sparse", cols * rows)]:
        factors = record[key]
        if not isinstance(factors, dict) or set(factors) != {str(t) for t in range(count)}:
            raise ValueError(f"{key} must contain exactly the term indices from 0 to {count - 1}")
        modes.append([read_factor(factors[str(t)], size, f"{key}[{t}]") for t in range(count)])

    terms = []
    for left, right, output in zip(*modes):
        # Orly flattens the transposed output for the trace pairing. Lean flattens AB.
        row_major = []
        for index, scalar in output:
            col, row = divmod(index, rows)
            row_major.append((row * cols + col, scalar))
        terms.append((left, right, row_major))
    return rows, inner, cols, terms


def lean_factor(entries):
    literals = []
    for index, scalar in entries:
        value = str(scalar.numerator)
        if scalar.denominator != 1:
            value += f" / {scalar.denominator}"
        literals.append(f"({index}, {value})")
    return "[" + ", ".join(literals) + "]"


def lean_certificate(rows, inner, cols, terms):
    count = len(terms)
    ring = "ℚ" if any(c.denominator != 1 for term in terms for factor in term for _, c in factor) else "ℤ"
    first, second, third = rows * inner, inner * cols, rows * cols
    namespace = f"OpenTanuki.Orly.MatMul{rows}x{inner}x{cols}Rank{count}"
    shape = f"{first} {second} {third} {ring}"
    matrix_dims = f"{rows} {inner} {cols}"
    tensor = f"(Tensor.matMul (R := {ring}) {matrix_dims})"
    yield "import OpenTanuki.Standard.Strassen"
    yield ""
    yield f"/-! A sparse decomposition of the matrix multiplication tensor `⟨{rows}, {inner}, {cols}⟩`. -/"
    yield ""
    yield f"namespace {namespace}"
    yield ""
    yield "open SparseDecomposition"
    yield ""

    parts = []
    for start in range(0, count, 32):
        name = f"part{len(parts)}"
        parts.append(name)
        yield f"private def {name} : List (Term {shape}) := ["
        chunk = terms[start:start + 32]
        for index, term in enumerate(chunk):
            rendered = ", ".join(lean_factor(factor) for factor in term)
            comma = "," if index + 1 < len(chunk) else ""
            yield f"  ⟨{rendered}⟩{comma}"
        yield "]"
        yield ""

    yield f"private def terms : List (Term {shape}) := " + (" ++ ".join(parts) or "[]")
    yield f"private def target := Tensor.matMulSparse (R := {ring}) {matrix_dims}"
    yield ""
    for i in range(first):
        yield f"private theorem slice{i} : checkSlice terms {i} (target {i}) = true := by decide +kernel"
    yield ""
    yield f"private theorem checked (i : Fin {first}) : checkSlice terms i (target i) = true := by"
    yield "  fin_cases i"
    for i in range(first):
        yield f"  · exact slice{i}"
    yield ""
    yield "/-- The sparse terms decompose the matrix multiplication tensor. -/"
    yield f"def decomposition : Decomposition {tensor} {count} := by"
    yield f"  have count : terms.length = {count} := by decide +kernel"
    yield "  simpa only [target, Tensor.toTensor_matMulSparse, count] using ofCheckedSlices terms target checked"
    yield ""
    yield "/-- The length of the decomposition bounds the tensor rank from above. -/"
    yield f"theorem rank_le : tensorRank {tensor} ≤ {count} :="
    yield "  tensorRank_le decomposition"
    yield ""
    yield ""
    if ring == "ℚ":
        yield "/-- The same decomposition bounds the rank over every field of characteristic zero. -/"
        yield "theorem rank_le_of_charZero (F : Type*) [Field F] [CharZero F] :"
        yield f"    tensorRank (Tensor.matMul (R := F) {matrix_dims}) ≤ {count} := by"
        yield "  simpa only [Tensor.matMul_map] using tensorRank_le (decomposition.map (Rat.castHom F))"
        transfer = "rank_le_of_charZero"
    else:
        yield "/-- The same decomposition bounds the rank over every commutative ring. -/"
        yield "theorem rank_le_of_commRing (R : Type*) [CommRing R] :"
        yield f"    tensorRank (Tensor.matMul (R := R) {matrix_dims}) ≤ {count} := by"
        yield "  simpa only [Tensor.matMul_map] using tensorRank_le (decomposition.map (Int.castRingHom R))"
        transfer = "rank_le_of_commRing"
    yield ""
    yield "#print axioms rank_le"
    yield f"#print axioms {transfer}"
    yield ""
    yield f"end {namespace}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scheme", type=Path, help="Orly JSON file")
    args = parser.parse_args()
    try:
        scheme = read_scheme(args.scheme)
    except (OSError, KeyError, TypeError, ValueError, ZeroDivisionError) as error:
        parser.error(f"{args.scheme}: {error}")
    print("\n".join(lean_certificate(*scheme)))


if __name__ == "__main__":
    main()
