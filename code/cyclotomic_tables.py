#!/usr/bin/env python3
"""Generate the kernel test data of tests/Tests/CyclotomicSpeed.lean.

All values are computed here independently of the Lean code: cyclotomic polynomials come from
sympy, products and conjugates are reduced modulo them by polynomial division, and the character
tables are written as sums of roots of unity from their closed forms and checked for row
orthogonality before they are emitted. The generated block replaces the lines between the
markers `-- BEGIN GENERATED` and `-- END GENERATED` of the test file.

Usage: python3 code/cyclotomic_tables.py [path-to-test-file]
"""

import random
import sys
from pathlib import Path

from sympy import Poly, Symbol, cyclotomic_poly, totient

X = Symbol("x")
ORDERS = [8, 12, 16, 24, 30, 60, 120]
PHI_ORDERS = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 18, 20, 21, 24, 30, 36, 60, 105, 120]


def phi_coeffs(m):
    """Coefficients of the m-th cyclotomic polynomial, lowest degree first."""
    return [int(c) for c in reversed(Poly(cyclotomic_poly(m, X), X).all_coeffs())]


def reduce(coeffs, m):
    """Power-basis coordinates of the polynomial `coeffs` modulo the m-th cyclotomic polynomial."""
    n = int(totient(m))
    if not any(coeffs):
        return [0] * n
    r = Poly(list(reversed(coeffs)), X).rem(Poly(cyclotomic_poly(m, X), X))
    out = [int(c) for c in reversed(r.all_coeffs())]
    return out + [0] * (n - len(out))


def mul(a, b, m):
    p = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            p[i + j] += u * v
    return reduce(p, m)


def conj(a, m):
    p = [0] * m
    for i, v in enumerate(a):
        p[(-i) % m] += v
    return reduce(p, m)


def zeta_pow(k, m):
    p = [0] * m
    p[k % m] = 1
    return reduce(p, m)


def root_sum(terms, e, m):
    """Coordinates in CycModel m of the sum of c ζ_e^k over the pairs (k, c) in `terms`."""
    assert m % e == 0
    p = [0] * m
    for k, c in terms:
        p[(k * (m // e)) % m] += c
    return reduce(p, m)


def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def lean(v):
    if isinstance(v, list):
        return "[" + ", ".join(lean(x) for x in v) + "]"
    return str(v)


# Character tables with five classes, entries as sums of roots of unity of order e.
# Each entry is a list of pairs (k, c) meaning the sum of c ζ_e^k.
def rational(rows):
    return [[[(0, v)] if v else [] for v in row] for row in rows]


GOLDEN = [(0, 1), (1, 1), (4, 1)]       # (1 + √5)/2 = 1 + ζ₅ + ζ₅⁴
GOLDEN_BAR = [(0, 1), (2, 1), (3, 1)]   # (1 - √5)/2 = 1 + ζ₅² + ζ₅³
TABLES = {
    "dihedralEight": dict(
        e=1, order=8, sizes=[1, 1, 2, 2, 2],
        rows=rational([[1, 1, 1, 1, 1], [1, 1, 1, -1, -1], [1, 1, -1, 1, -1],
                       [1, 1, -1, -1, 1], [2, -2, 0, 0, 0]])),
    "symmetricFour": dict(
        e=1, order=24, sizes=[1, 6, 3, 8, 6],
        rows=rational([[1, 1, 1, 1, 1], [1, -1, 1, 1, -1], [2, 0, 2, -1, 0],
                       [3, 1, -1, 0, -1], [3, -1, -1, 0, 1]])),
    "alternatingFive": dict(
        e=5, order=60, sizes=[1, 15, 20, 12, 12],
        rows=[[[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]],
              [[(0, 3)], [(0, -1)], [], GOLDEN, GOLDEN_BAR],
              [[(0, 3)], [(0, -1)], [], GOLDEN_BAR, GOLDEN],
              [[(0, 4)], [], [(0, 1)], [(0, -1)], [(0, -1)]],
              [[(0, 5)], [(0, 1)], [(0, -1)], [], []]]),
    "frobeniusTwenty": dict(
        e=4, order=20, sizes=[1, 4, 5, 5, 5],
        rows=[[[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]],
              [[(0, 1)], [(0, 1)], [(0, -1)], [(1, 1)], [(3, 1)]],
              [[(0, 1)], [(0, 1)], [(0, 1)], [(0, -1)], [(0, -1)]],
              [[(0, 1)], [(0, 1)], [(0, -1)], [(3, 1)], [(1, 1)]],
              [[(0, 4)], [(0, -1)], [], [], []]]),
}
ORTHO = {8: "dihedralEight", 12: "symmetricFour", 16: "dihedralEight", 24: "symmetricFour",
         30: "alternatingFive", 60: "alternatingFive", 120: "alternatingFive"}
EXTRA_ORTHO = {20: "frobeniusTwenty", 60: "frobeniusTwenty"}


def table_coords(name, m):
    t = TABLES[name]
    rows = [[trim(root_sum(entry, t["e"], m)) for entry in row] for row in t["rows"]]
    # row orthogonality, computed here
    n = int(totient(m))
    for i, ri in enumerate(rows):
        for j, rj in enumerate(rows):
            tot = [0] * n
            for c, x, y in zip(t["sizes"], ri, rj):
                pr = mul(x or [0], conj(y or [0], m), m)
                tot = [s + c * v for s, v in zip(tot, pr)]
            want = [t["order"] if i == j else 0] + [0] * (n - 1)
            assert tot == want, (name, m, i, j, tot)
    return rows


DESCRIPTION = {"dihedralEight": "the dihedral group of order 8",
               "symmetricFour": "the symmetric group of degree 4",
               "alternatingFive": "the alternating group of degree 5",
               "frobeniusTwenty": "the Frobenius group of order 20"}


def ortho_example(w, m, name, t):
    w("example {i j : ℕ} (hi : i < 5) (hj : j < 5) :")
    w(f"    (List.zipWith3 (fun (c : ℤ) x y => (c : ℚ) • (ofInts {m} x * conjugate (ofInts {m} y)))")
    w(f"      {lean(t['sizes'])} ({name}.getD i []) ({name}.getD j [])).sum =")
    w(f"      ofInts {m} (if i = j then [{t['order']}] else []) :=")
    w("  orthogonality_of_check (by decide +kernel) hi hj")
    w("")


def generate():
    out = []
    w = out.append
    w("-- BEGIN GENERATED")
    w("-- Generated by code/cyclotomic_tables.py; do not edit by hand.")
    w("")
    w("/-! #### Cyclotomic polynomials -/")
    w("")
    for m in PHI_ORDERS:
        w(f"example : cycLow {m} = {lean(phi_coeffs(m)[:-1])} := by decide +kernel")
        w("")
    w("/-! #### Products, conjugates, and powers in coordinates -/")
    w("")
    for m in ORDERS:
        rnd = random.Random(1000 + m)
        n = int(totient(m))
        a = [rnd.randint(-9, 9) for _ in range(n)]
        b = [rnd.randint(-9, 9) for _ in range(n)]
        w(f"example : mul {m} {lean(a)}")
        w(f"    {lean(b)} =")
        w(f"    {lean(mul(a, b, m))} := by decide +kernel")
        w("")
    for m in [12, 30, 60]:
        rnd = random.Random(2000 + m)
        n = int(totient(m))
        a = [rnd.randint(-9, 9) for _ in range(n)]
        k = rnd.randint(m, 3 * m)
        w(f"example : conj {m} {lean(a)} =")
        w(f"    {lean(conj(a, m))} := by decide +kernel")
        w("")
        w(f"example : zetaPow {m} {k} = {lean(zeta_pow(k, m))} := by decide +kernel")
        w("")
    w("/-! #### Packed checks of single products -/")
    w("")
    for m in ORDERS:
        rnd = random.Random(1000 + m)
        n = int(totient(m))
        a = [rnd.randint(-9, 9) for _ in range(n)]
        b = [rnd.randint(-9, 9) for _ in range(n)]
        w(f"example : (CycTerm.mul (.lit {lean(a)})")
        w(f"    (.lit {lean(b)})).check {m}")
        w(f"    {lean(mul(a, b, m))} = true := by decide +kernel")
        w("")
    w("/-! #### Packed checks of ten-term inner products -/")
    w("")
    for m in ORDERS:
        rnd = random.Random(3000 + m)
        n = int(totient(m))
        wts = [rnd.randint(1, 20) for _ in range(10)]
        xs = [[rnd.randint(-3, 3) for _ in range(n)] for _ in range(10)]
        ys = [[rnd.randint(-3, 3) for _ in range(n)] for _ in range(10)]
        tot = [0] * n
        for c, x, y in zip(wts, xs, ys):
            pr = mul(x, conj(y, m), m)
            tot = [s + c * v for s, v in zip(tot, pr)]
        w(f"private def innerLeft{m} : List (List ℤ) := {lean(xs)}")
        w("")
        w(f"private def innerRight{m} : List (List ℤ) := {lean(ys)}")
        w("")
        w(f"example : (CycTerm.innerTerm {lean(wts)} innerLeft{m} innerRight{m}).check {m}")
        w(f"    {lean(tot)} = true := by decide +kernel")
        w("")
        bad = list(tot)
        bad[0] += 1
        w(f"example : (CycTerm.innerTerm {lean(wts)} innerLeft{m} innerRight{m}).check {m}")
        w(f"    {lean(bad)} = false := by decide +kernel")
        w("")
    w("/-! #### Row orthogonality of character tables -/")
    w("")
    for m in ORDERS:
        name = ORTHO[m]
        t = TABLES[name]
        w(f"/-- The character table of {DESCRIPTION[name]} in `CycModel {m}`. -/")
        w(f"private def table{m} : List (List (List ℤ)) := {lean(table_coords(name, m))}")
        w("")
        ortho_example(w, m, f"table{m}", t)
    for m, name in EXTRA_ORTHO.items():
        t = TABLES[name]
        w(f"/-- The character table of {DESCRIPTION[name]} in `CycModel {m}`. -/")
        w(f"private def frobenius{m} : List (List (List ℤ)) := {lean(table_coords(name, m))}")
        w("")
        ortho_example(w, m, f"frobenius{m}", t)
    w("-- END GENERATED")
    return "\n".join(out)


def main():
    path = Path(sys.argv[1] if len(sys.argv) > 1 else
                Path(__file__).resolve().parent.parent / "tests" / "Tests" / "CyclotomicSpeed.lean")
    text = path.read_text()
    start = text.index("-- BEGIN GENERATED")
    end = text.index("-- END GENERATED") + len("-- END GENERATED")
    path.write_text(text[:start] + generate() + text[end:])


if __name__ == "__main__":
    main()
