import Catalogue.Support.Matrices

/-! The LDL factorization: M001107 (LDL factorization), a rational map over a field. The symmetric
matrix `S` is given by its entries on and above the diagonal in row-major order, and the output
lists the entries of `L - I + D` on and below the diagonal in row-major order. With rows and columns
counted from `0`, the diagonal entry `d_j` is `Δ_(j+1) / Δ_j` and the entry below the diagonal is
`l_ij = det S[0, …, j-1, i; 0, …, j] / Δ_(j+1)`, where `Δ_k` is the leading principal minor of size
`k`; these are the record's formulas with indices shifted by one. -/

namespace Catalogue

open OpenTanuki

/-- The LDL factorization `S = LDLᵀ` of a symmetric `n × n` matrix `S` over a field `F`, given by
its entries `s_ij`, `i ≤ j`, in row-major order, with `L` unit lower triangular and `D` diagonal:
the entries of `L - I + D` on and below the diagonal in row-major order, `l_ij` below the diagonal
and `d_j` on it, as rational functions of the coordinates of `S`. -/
noncomputable def ldlFactorization (n : ℕ) (F : Type*) [Field F] :
    Fin (n * (n + 1) / 2) → StraightLine.Division.RatFun (n * (n + 1) / 2) F :=
  let S := symmetricOfCoords n (StraightLine.Division.vars (n * (n + 1) / 2) F)
  lowerEntries n (Matrix.of fun i j =>
    if i = j then leadingMinor S (j + 1) j.2 / leadingMinor S j j.2.le
    else borderedMinor S j i j / leadingMinor S (j + 1) j.2)

end Catalogue
