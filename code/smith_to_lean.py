#!/usr/bin/env python3
"""Compute a Smith form and emit its Lean certificate from a JSON integer matrix."""

import argparse
import json
from pathlib import Path
import re


def identity(size):
    return [[int(i == j) for j in range(size)] for i in range(size)]


def add_row(matrix, target, source, factor):
    matrix[target] = [x + factor * y for x, y in zip(matrix[target], matrix[source])]


def add_column(matrix, target, source, factor):
    for row in matrix:
        row[target] += factor * row[source]


def swap_rows(matrix, i, j):
    matrix[i], matrix[j] = matrix[j], matrix[i]


def swap_columns(matrix, i, j):
    for row in matrix:
        row[i], row[j] = row[j], row[i]


class SmithReduction:
    def __init__(self, entries, columns):
        self.matrix = [row[:] for row in entries]
        self.rows = len(entries)
        self.columns = columns
        self.left = identity(self.rows)
        self.left_inverse = identity(self.rows)
        self.right = identity(self.columns)
        self.right_inverse = identity(self.columns)

    def add_row(self, target, source, factor):
        add_row(self.matrix, target, source, factor)
        add_row(self.left, target, source, factor)
        add_column(self.left_inverse, source, target, -factor)

    def add_column(self, target, source, factor):
        add_column(self.matrix, target, source, factor)
        add_column(self.right, target, source, factor)
        add_row(self.right_inverse, source, target, -factor)

    def swap_rows(self, i, j):
        swap_rows(self.matrix, i, j)
        swap_rows(self.left, i, j)
        swap_columns(self.left_inverse, i, j)

    def swap_columns(self, i, j):
        swap_columns(self.matrix, i, j)
        swap_columns(self.right, i, j)
        swap_rows(self.right_inverse, i, j)

    def negate_row(self, i):
        self.matrix[i] = [-x for x in self.matrix[i]]
        self.left[i] = [-x for x in self.left[i]]
        for row in self.left_inverse:
            row[i] = -row[i]

    def reduce_pivot(self, k):
        while True:
            pivot = self.matrix[k][k]
            row = next((i for i in range(k + 1, self.rows) if self.matrix[i][k]), None)
            if row is not None:
                quotient, remainder = divmod(self.matrix[row][k], pivot)
                self.add_row(row, k, -quotient)
                if remainder:
                    self.swap_rows(row, k)
                continue
            column = next((j for j in range(k + 1, self.columns) if self.matrix[k][j]), None)
            if column is not None:
                quotient, remainder = divmod(self.matrix[k][column], pivot)
                self.add_column(column, k, -quotient)
                if remainder:
                    self.swap_columns(column, k)
                continue
            row = next((i for i in range(k + 1, self.rows)
                        if any(value % pivot for value in self.matrix[i][k + 1:])), None)
            if row is None:
                break
            # Bring a nondivisible entry into the pivot row so the next remainder decreases the pivot.
            self.add_row(k, row, 1)

    def reduce(self):
        for k in range(min(self.rows, self.columns)):
            position = next(((i, j) for i in range(k, self.rows) for j in range(k, self.columns)
                             if self.matrix[i][j]), None)
            if position is None:
                break
            row, column = position
            self.swap_rows(row, k)
            self.swap_columns(column, k)
            self.reduce_pivot(k)
            if self.matrix[k][k] < 0:
                self.negate_row(k)
        return [self.matrix[i][i] for i in range(min(self.rows, self.columns))]


def read_matrix(path):
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict) or set(data) != {"rows", "cols", "entries"}:
        raise ValueError("expected a JSON object with rows, cols, and entries")
    rows, columns, entries = data["rows"], data["cols"], data["entries"]
    if any(type(size) is not int or size < 0 for size in (rows, columns)):
        raise ValueError("rows and cols must be nonnegative integers")
    if (not isinstance(entries, list) or len(entries) != rows or
            any(not isinstance(row, list) or len(row) != columns or
                any(type(value) is not int for value in row) for row in entries)):
        raise ValueError("entries must have the specified dimensions and contain only integers")
    return entries, columns


def lean_vector(entries):
    return "![" + ", ".join(str(value) for value in entries) + "]"


def lean_matrix(entries):
    return "Matrix.of ![" + ",\n    ".join(lean_vector(row) for row in entries) + "]"


def lean_certificate(entries, columns, namespace):
    reduction = SmithReduction(entries, columns)
    factors = reduction.reduce()
    yield "import OpenTanuki.GroupTheory.Certificates.SmithNormalForm"
    yield ""
    yield f"namespace {namespace}"
    yield ""
    yield "open OpenTanuki.GroupTheory"
    yield ""
    yield "/-- The integer presentation matrix. -/"
    yield f"def presentation : Matrix (Fin {len(entries)}) (Fin {columns}) ℤ :="
    yield "  " + lean_matrix(entries)
    yield ""
    yield "/-- The row and column transformations and diagonal factors. -/"
    yield f"def certificate : SmithCertificate {len(entries)} {columns} where"
    for name, matrix in [("left", reduction.left), ("leftInv", reduction.left_inverse),
                         ("right", reduction.right), ("rightInv", reduction.right_inverse)]:
        yield f"  {name} := {lean_matrix(matrix)}"
    yield f"  factors := {lean_vector(factors)}"
    yield ""
    yield "set_option maxRecDepth 10000 in"
    yield "set_option maxHeartbeats 3000000 in"
    yield "/-- The recorded transformations realize the proposed Smith diagonal. -/"
    yield "theorem checked : certificate.check presentation = true := by decide +kernel"
    yield ""
    yield f"end {namespace}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("matrix", type=Path, help="JSON object with rows, cols, and entries")
    parser.add_argument("--namespace", default="OpenTanuki.GroupTheory.Certificates.GeneratedSmith",
                        help="namespace for the generated declarations")
    args = parser.parse_args()
    try:
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*", args.namespace):
            raise ValueError("--namespace must be a dotted Lean identifier")
        entries, columns = read_matrix(args.matrix)
        print("\n".join(lean_certificate(entries, columns, args.namespace)))
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
