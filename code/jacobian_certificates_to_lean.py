"""Generates the Lean certificates of the binary Jacobian ranks of generic decompositions.

The Jacobian matrix of the entries of a sum of h pure tensors in format m x n x k, with
respect to the coordinates of the factors, is evaluated over the two-element field at one
binary point. The coordinate j of factor i of term t is bit j of the little-endian integer
given by the SHAKE256 digest of the ASCII string "cp-jacobian/0/t/i". The cases are the
53-term boxes 12 x 12 x 13, 8 x 11 x 25, and 10 x 10 x 22 with ranks 1851, 2200, and 2116,
and the projection boxes 11 x 11 x 12 with 41 and 42 terms and ranks 1312 and 1344.

For each case the script selects rho independent Jacobian columns greedily in column order,
then computes by Gauss-Jordan elimination a matrix C with rho rows and one column per
position whose product with the selected columns is the identity. Column p of C
is written as a rho-bit number, so the Lean check XORs the numbers at the support of each
selected column and compares the result with a power of two. The selected columns are
split into chunks that are checked in separate modules.

Usage: python3 code/jacobian_certificates_to_lean.py [--chunk N] [--only NAME ...]
"""
import argparse
from hashlib import shake_256
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "lean/OpenTanuki/Additivity/ExplicitPair/JacobianCertificates"
MODULE = "OpenTanuki.Additivity.ExplicitPair.JacobianCertificates"
NAMESPACE = "OpenTanuki.Additivity.ExplicitPair.JacobianCertificate"
PUBLIC = "OpenTanuki.Additivity.ExplicitPair"
TERMS = 53
POINT_BYTES = 4

# name, format, number of terms, rank, and the role of the rank in the lower bound
CASES = [
    ("Box12x12x13", (12, 12, 13), 53, 1851,
     "This is the rank `J((12, 12, 13), 53)` of the full core format. It enters the projection test\n"
     "with loss zero, the restricted tangent comparison, and the projected tangent seed of the\n"
     "coordinate strips."),
    ("Box8x11x25", (8, 11, 25), 53, 2200,
     "This is the rank `J((8, 11, 25), 53)` of a raw crop box, a starting bound of the coordinate\n"
     "strips."),
    ("Box10x10x22", (10, 10, 22), 53, 2116,
     "This is the rank `J((10, 10, 22), 53)` of a raw crop box, a starting bound of the coordinate\n"
     "strips."),
    ("Box11x11x12Terms41", (11, 11, 12), 41, 1312,
     "This is the rank `J((11, 11, 12), 41)` of the projection test with loss one for the profile\n"
     "`(0, 0, 1)`, whose modifications cost 25 parameters."),
    ("Box11x11x12Terms42", (11, 11, 12), 42, 1344,
     "This is the rank `J((11, 11, 12), 42)` of the projection test with loss one for the profile\n"
     "`(0, 1, 0)`, whose modifications cost 23 parameters."),
]


def point_value(t, i, nbytes=POINT_BYTES):
    seed = f"cp-jacobian/0/{t}/{i}".encode("ascii")
    return int.from_bytes(shake_256(seed).digest(nbytes), "little")


def master_point():
    """The factor coordinates of the point as 32-bit masks, checked against the digests
    truncated to every width used."""
    point = [[point_value(t, i) for i in range(3)] for t in range(TERMS)]
    for t, i in product(range(TERMS), range(3)):
        for width in (8, 10, 11, 12, 13, 22, 25):
            short = point_value(t, i, -(-width // 8))
            mask = (1 << width) - 1
            assert short & mask == point[t][i] & mask
    return point


def columns(shape, h, point):
    """The packed Jacobian columns, term by term and factor by factor, with position
    i*n*k + j*k + o."""
    m, n, k = shape
    cols = []
    for t in range(h):
        x, y, z = ([j for j in range(w) if point[t][i] >> j & 1]
                   for i, w in enumerate(shape))
        yz = sum(1 << (j * k + o) for j, o in product(y, z))
        xz = sum(1 << (i * n * k + o) for i, o in product(x, z))
        xy = sum(1 << (i * n * k + j * k) for i, j in product(x, y))
        cols += ([yz << (i * n * k) for i in range(m)] +
                 [xz << (j * k) for j in range(n)] +
                 [xy << o for o in range(k)])
    return cols


def greedy(cols):
    """The indices of the columns independent of all earlier ones."""
    pivots, chosen = {}, []
    for q, col in enumerate(cols):
        while col:
            lead = col.bit_length() - 1
            if lead not in pivots:
                pivots[lead] = col
                chosen.append(q)
                break
            col ^= pivots[lead]
    return chosen


def left_inverse(vecs):
    """Gauss-Jordan elimination on the selected columns. Returns a map from pivot positions
    p to rho-bit numbers c_p with XOR of c_p over the support of column i equal to 2^i."""
    rows = []  # pairs [vector, tag]; every pivot row is zero at the other pivots
    pivot_of = {}
    for i, v in enumerate(vecs):
        tag = 1 << i
        for p, r in pivot_of.items():
            if v >> p & 1:
                v ^= rows[r][0]
                tag ^= rows[r][1]
        assert v, "selected columns are dependent"
        p = (v & -v).bit_length() - 1
        for r in range(len(rows)):
            if rows[r][0] >> p & 1:
                rows[r][0] ^= v
                rows[r][1] ^= tag
        pivot_of[p] = len(rows)
        rows.append([v, tag])
    return {p: rows[r][1] for p, r in pivot_of.items()}


def certificate(shape, h, rho, point):
    m, n, k = shape
    cols = columns(shape, h, point)
    chosen = greedy(cols)
    assert len(chosen) == rho, (shape, h, len(chosen), rho)
    inv = left_inverse([cols[q] for q in chosen])
    data = [inv.get(p, 0) for p in range(m * n * k)]
    for i, q in enumerate(chosen):
        acc, col = 0, cols[q]
        while col:
            p = (col & -col).bit_length() - 1
            acc ^= data[p]
            col &= col - 1
        assert acc == 1 << i
    return chosen, data


def lean_nat(v):
    return "0" if v == 0 else hex(v)


def wrap(items, indent, width=100):
    lines, line = [], indent
    for s in items:
        if len(line) + len(s) + 2 > width and line.strip():
            lines.append(line.rstrip())
            line = indent
        line += s + ", "
    lines.append(line.rstrip().rstrip(","))
    return "\n".join(lines)


def point_module(point):
    def lst(i):
        return wrap([str(point[t][i]) for t in range(TERMS)], "    ")
    names = ["first", "second", "third"]
    defs = []
    for i, name in enumerate(["pointX", "pointY", "pointZ"]):
        defs.append(f"""/-- The {names[i]} factors of the terms `0, ..., {TERMS - 1}` of the binary point, as bit masks:
bit `j` of entry `t` is the coordinate `j` of the {names[i]} factor of term `t`. Entry `t` is the
little-endian value of the first {POINT_BYTES} bytes of the SHAKE256 digest of the ASCII string
`cp-jacobian/0/t/{i}`. -/
def {name} : List ℕ :=
  [{lst(i).strip()}]
""")
    return f"""import {MODULE}.Basic

/-! The binary point of the Jacobian rank certificates.

The coordinate `j` of the factor in mode `i` of term `t` is bit `j` of the little-endian integer
given by the SHAKE256 digest of the ASCII string `cp-jacobian/0/t/i`. The digest is an extendable
output, so a longer digest begins with a shorter one, and the point does not depend on how many
bytes are read. The masks below keep {8 * POINT_BYTES} bits of each factor for the first {TERMS} terms,
which covers every format and number of terms in the certificates. -/

namespace {NAMESPACE}

{chr(10).join(defs)}
end {NAMESPACE}

namespace {PUBLIC}

open {NAMESPACE}

/-- The binary point of the Jacobian rank certificates, at the factor coordinates of a
decomposition with `h` terms in format `m × n × k`. The coordinate `j` of the factor in mode `i`
of term `t` is bit `j` of the little-endian integer given by the SHAKE256 digest of the ASCII
string `cp-jacobian/0/t/i`, for `t < {TERMS}` and `j < {8 * POINT_BYTES}`. -/
def jacobianPoint {{m n k h : ℕ}} : FactorCoord m n k h → ZMod 2 :=
  binaryPoint (fun t => pointX.getD t 0) (fun t => pointY.getD t 0) (fun t => pointZ.getD t 0)

end {PUBLIC}
"""


def data_module(name, shape, h, rho, chosen, data, chunk):
    m, n, k = shape
    blocks = []
    for a in range(m):
        rows = []
        for b in range(n):
            vals = [lean_nat(data[a * n * k + b * k + o]) for o in range(k)]
            rows.append("[" + wrap(vals, "      ").strip() + "]")
        blocks.append("[" + (",\n    ").join(rows) + "]")
    table = "[" + (",\n  ").join(blocks) + "]"
    chunks = [chosen[s:s + chunk] for s in range(0, len(chosen), chunk)]
    sel_defs = []
    for c, part in enumerate(chunks):
        sel_defs.append(f"""/-- The codes of the selected columns `{c * chunk}` to `{c * chunk + len(part) - 1}`. -/
def sel{c} : List ℕ :=
  [{wrap([str(q) for q in part], "    ").strip()}]
""")
    all_sel = " ++ ".join(f"sel{c}" for c in range(len(chunks)))
    return f"""import {MODULE}.Point

/-! The data of the certificate that the Jacobian matrix of the generic decomposition with {h} terms
in format `{m} × {n} × {k}`, evaluated at the binary point, has rank at least {rho} over `𝔽₂`.

The table holds a {rho}-bit number at each position `(a, b, c)`, and it is zero outside {rho}
positions. A selected column is given by its code `t ({m} + {n} + {k}) + j` with `j < {m + n + k}`: it is
the column of the coordinate `j` of the first factor of term `t` if `j < {m}`, of the coordinate
`j - {m}` of the second factor if `{m} ≤ j < {m + n}`, and of the coordinate `j - {m + n}` of the third
factor otherwise. The exclusive or of the table over the support of the selected column `i` is
`2^i`. -/

namespace {NAMESPACE}.{name}

/-- The table of the left inverse of the selected columns, indexed by the positions `(a, b, c)`. -/
noncomputable def table : List (List (List ℕ)) :=
  {table}

{chr(10).join(sel_defs)}
/-- The codes of all selected columns. -/
def sel : List ℕ := {all_sel}

/-- The exclusive or of the table over the support of the Jacobian column with a given code. -/
noncomputable def columnValue : ℕ → ℕ :=
  colValCode table {m} {n} {k} {h} (fun t => pointX.getD t 0) (fun t => pointY.getD t 0)
    (fun t => pointZ.getD t 0)

end {NAMESPACE}.{name}
""", len(chunks)


def check_module(name, shape, h, c, start, length):
    m, n, k = shape
    return f"""import {MODULE}.{name}.Data

/-! The check of the selected columns `{start}` to `{start + length - 1}` of the certificate for the
Jacobian matrix of the generic decomposition with {h} terms in format `{m} × {n} × {k}`. -/

namespace {NAMESPACE}.{name}

/-- The exclusive or of the table over the support of the selected column `i` is `2^i`, for
`{start} ≤ i < {start + length}`. -/
theorem sel{c}_ok : checkFrom columnValue sel{c} {start} = true := by
  decide +kernel

end {NAMESPACE}.{name}
"""


def theorem_name(shape, h):
    m, n, k = shape
    return f"le_rank_jacobian_{m}_{n}_{k}" + ("" if h == TERMS else f"_terms{h}")


def rank_module(name, shape, h, rho, role, nchunks, chunk):
    m, n, k = shape
    imports = "\n".join(f"import {MODULE}.{name}.Check{c}" for c in range(nchunks))
    lengths = "\n\n".join(
        f"/-- The number of selected columns in part {c}. -/\n"
        f"theorem length_sel{c} : sel{c}.length = {min(chunk, rho - c * chunk)} := by\n"
        f"  decide +kernel"
        for c in range(nchunks))
    lemmas = wrap(["sel", "List.append_assoc", "checkFrom_append"] +
                  [f"length_sel{c}" for c in range(nchunks - 1)] +
                  [f"sel{c}_ok" for c in range(nchunks)] + ["Nat.reduceAdd", "Bool.and_self"],
                  "    ").strip()
    lengths_simp = wrap(["sel", "List.length_append"] +
                        [f"length_sel{c}" for c in range(nchunks)] + ["Nat.reduceAdd"],
                        "    ").strip()
    return f"""{imports}

/-! The binary Jacobian rank of the generic decomposition with {h} terms in format `{m} × {n} × {k}`.
{role} -/

namespace {NAMESPACE}.{name}

{lengths}

/-- The exclusive or of the table over the support of the selected column `i` is `2^i`, for
every `i < {rho}`. -/
theorem sel_ok : checkFrom columnValue sel 0 = true := by
  simp only [{lemmas}]

/-- There are {rho} selected columns. -/
theorem length_sel : sel.length = {rho} := by
  simp only [{lengths_simp}]

end {NAMESPACE}.{name}

namespace {PUBLIC}

open MvPolynomial {NAMESPACE}

/-- Let `J` be the Jacobian matrix of the entries of the generic sum of {h} pure tensors in format
`{m} × {n} × {k}`, with respect to the coordinates of the factors, evaluated at the binary point
`jacobianPoint`. Then `J` has rank at least {rho} over `𝔽₂`. -/
theorem {theorem_name(shape, h)} :
    {rho} ≤ ((jacobianMatrix (genericEntries (ZMod 2) {m} {n} {k} {h})).map
      (eval jacobianPoint)).rank :=
  le_rank_jacobian _ _ _ {name}.table {name}.sel {name}.length_sel
    {name}.sel_ok

end {PUBLIC}
"""


def summary_module(cases):
    imports = "\n".join(["import Mathlib.Algebra.Field.ZMod"] +
                        [f"import {MODULE}.{name}" for name, *_ in cases])
    rows = "\n".join(f"- `{theorem_name(shape, h)}`: {h} terms in format `{shape[0]} × {shape[1]} × "
                     f"{shape[2]}`, rank at least {rho};" for name, shape, h, rho, role in cases)
    rows = rows[:-1] + "."
    cors = []
    for name, shape, h, rho, role in cases:
        m, n, k = shape
        base = theorem_name(shape, h)
        cors.append(f"""/-- Let `K ⊆ L` be fields with `K` of characteristic zero, and let `a`, `b`, `c` be the factors of
{h} terms in format `{m} × {n} × {k}` over `L`, with coordinates algebraically independent over `K`.
Then the entries of `∑ t, a t ⊗ b t ⊗ c t` generate a field of transcendence degree at least {rho}
over `K`. -/
theorem {base.replace("le_rank_jacobian", "le_trdeg_entrySet")} {{K : Type*}} {{L : Type v}} [Field K]
    [CharZero K] [Field L] [Algebra K L] {{a : Fin {h} → Vec {m} L}} {{b : Fin {h} → Vec {n} L}}
    {{c : Fin {h} → Vec {k} L}} (hx : AlgebraicIndependent K (factorCoords a b c)) :
    (({rho} : ℕ) : Cardinal.{{v}}) ≤ Algebra.trdeg K
      (IntermediateField.adjoin K (∑ t, Tensor.pure (a t) (b t) (c t)).entrySet) :=
  le_trdeg_entrySet_of_le_rank_jacobian jacobianPoint {base} hx
""")
    return f"""{imports}

/-! Binary Jacobian ranks of generic decompositions.

Let `J(b, h)` be the rank over `𝔽₂` of the Jacobian matrix of the entries of the generic sum of
`h` pure tensors in format `b₀ × b₁ × b₂`, with respect to the coordinates of the factors,
evaluated at the binary point `jacobianPoint`. The following bounds are certified in the kernel:

{rows}

Each bound `ρ` comes from a certificate: `ρ` selected columns of `J` and a matrix with `ρ` rows whose
product with them is the identity, checked by exclusive or on bit-packed numbers. A nonzero minor
at the binary point is a nonzero minor of the integer Jacobian matrix, so each rank is also a lower
bound for the transcendence degree of the entries of a sum of pure tensors whose factors have
algebraically independent coordinates over a field of characteristic zero. -/

namespace {PUBLIC}

universe v

open {NAMESPACE}

{chr(10).join(cors)}
end {PUBLIC}
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--chunk", type=int, default=500)
    ap.add_argument("--only", nargs="*")
    ap.add_argument("--out", type=Path, default=OUT)
    args = ap.parse_args()
    point = master_point()
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "Point.lean").write_text(point_module(point))
    for name, shape, h, rho, role in CASES:
        if args.only and name not in args.only:
            continue
        chosen, data = certificate(shape, h, rho, point)
        d = args.out / name
        d.mkdir(exist_ok=True)
        text, nchunks = data_module(name, shape, h, rho, chosen, data, args.chunk)
        (d / "Data.lean").write_text(text)
        for c in range(nchunks):
            start = c * args.chunk
            length = min(args.chunk, rho - start)
            (d / f"Check{c}.lean").write_text(check_module(name, shape, h, c, start, length))
        (args.out / f"{name}.lean").write_text(
            rank_module(name, shape, h, rho, role, nchunks, args.chunk))
        print(name, shape, h, rho, "chunks", nchunks)
    summary = args.out.parent / "JacobianCertificates.lean"
    summary.write_text(summary_module(CASES))


if __name__ == "__main__":
    main()
