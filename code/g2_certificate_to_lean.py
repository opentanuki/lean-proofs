"""Generates the Lean data of the G2 dimension certificates: product, left-division, and
right-division tables of the octonions and the split octonions, sparse pivots of the
derivation equations, and a sparse basis of 14 integer derivations dual to 14 free entries."""
from g2_derivations import tensor_from_mul, cd_mul_vec, zorn_mul, derivation_matrix, rank
from fractions import Fraction
from g2_pivots import greedy

def kernel_basis(A):
    r, piv, M = rank(A)
    free = [c for c in range(64) if c not in piv]
    basis = []
    for f in free:
        v = [Fraction(0)] * 64
        v[f] = Fraction(1)
        for row_i, pc in enumerate(piv):
            v[pc] = -M[row_i][f]
        basis.append([int(x) for x in v])
    return free, basis

def tables(T):
    pidx = [[0] * 8 for _ in range(8)]; psgn = [[0] * 8 for _ in range(8)]
    lidx = [[0] * 8 for _ in range(8)]; lsgn = [[0] * 8 for _ in range(8)]
    ridx = [[0] * 8 for _ in range(8)]; rsgn = [[0] * 8 for _ in range(8)]
    for (i, j, k), v in T.items():
        assert psgn[i][j] == 0; pidx[i][j] = k; psgn[i][j] = v
        assert lsgn[j][k] == 0; lidx[j][k] = i; lsgn[j][k] = v
        assert rsgn[i][k] == 0; ridx[i][k] = j; rsgn[i][k] = v
    return pidx, psgn, lidx, lsgn, ridx, rsgn

def mat(m):
    return "!![" + "; ".join(", ".join(str(x) for x in r) for r in m) + "]"

def main():
  out = []
  O = tensor_from_mul(lambda x, y: cd_mul_vec(3, x, y), 8)
  Z = tensor_from_mul(zorn_mul, 8)
  for name, T, units in [("octonion", O, (1, -1, 2, -2)), ("splitOctonion", Z, (1, -1))]:
      A = derivation_matrix(T, 8)
      free, basis = kernel_basis(A)
      pv, rem = greedy(A, units, free)
      assert len(pv) == 50 and not rem
      rows = [(r // 64, (r // 8) % 8, r % 8) for r, c in pv]
      cols = [(c // 8, c % 8) for r, c in pv]
      tb = tables(T)
      names = ["ProductIndex", "ProductSign", "LeftIndex", "LeftSign", "RightIndex", "RightSign"]
      descr = ["The index `k` with `e_i e_j = s e_k`", "The sign `s` with `e_i e_j = s e_k`",
               "The index `a` with `e_a e_j` a multiple of `e_k`, at `(j, k)`",
               "The coefficient of `e_k` in `e_a e_j`, at `(j, k)`",
               "The index `b` with `e_i e_b` a multiple of `e_k`, at `(i, k)`",
               "The coefficient of `e_k` in `e_i e_b`, at `(i, k)`"]
      for nm, t, ds in zip(names, tb, descr):
          ty = "(Fin 8)" if "Index" in nm else "ℤ"
          out.append(f"/-- {ds}, for the {name}s (`0` when there is none). -/")
          out.append(f"private def {name}{nm} : Matrix (Fin 8) (Fin 8) {ty} :=\n  {mat(t)}\n")
      out.append(f"/-- Rows `(i, j, k)` of the {name} pivots. -/")
      out.append(f"private def {name}PivotRows : Fin 50 → Fin 8 × Fin 8 × Fin 8 :=\n  ![" +
            ", ".join(f"({i}, {j}, {k})" for i, j, k in rows) + "]\n")
      out.append(f"/-- Columns `(r, c)` of the {name} pivots. -/")
      out.append(f"private def {name}PivotCols : Fin 50 → Fin 8 × Fin 8 :=\n  ![" +
            ", ".join(f"({r}, {c})" for r, c in cols) + "]\n")
      out.append(f"/-- The free entries `(r, c)` of the {name} derivations. -/")
      out.append(f"private def {name}FreeEntries : Fin 14 → Fin 8 × Fin 8 :=\n  ![" +
            ", ".join(f"({f // 8}, {f % 8})" for f in free) + "]\n")
      out.append(f"/-- The nonzero entries `(r, c, value)` of a basis of the integer {name} derivations, dual\nto the free entries. -/")
      lines = []
      for v in basis:
          ent = [(c // 8, c % 8, x) for c, x in enumerate(v) if x != 0]
          lines.append("[" + ", ".join(f"({r}, {c}, {x})" for r, c, x in ent) + "]")
      out.append(f"private def {name}DerivationData : Fin 14 → List (Fin 8 × Fin 8 × ℤ) :=\n  ![" +
            ",\n    ".join(lines) + "]\n")
  print(wrap("\n".join(out)))

def wrap(text, width=100):
    out = []
    for line in text.splitlines():
        if len(line) <= width:
            out.append(line); continue
        indent = "    "
        cur = line
        first = True
        while len(cur) > width:
            cut = cur.rfind(", ", 0, width - 1)
            if cut <= len(indent):
                break
            out.append(cur[:cut + 1])
            cur = indent + cur[cut + 2:]
        out.append(cur)
    return "\n".join(out)


if __name__ == "__main__":
    main()
