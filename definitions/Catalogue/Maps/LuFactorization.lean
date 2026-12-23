import Catalogue.Support.Matrices

/-! The LU factorization: M001106 (LU factorization), a rational map over a field. With rows and
columns counted from `0`, the entry `(i, j)` of `L - I + U` is
`u_ij = det X[0, …, i-1, i; 0, …, i-1, j] / Δ_i` for `i ≤ j` and
`l_ij = det X[0, …, j-1, i; 0, …, j] / Δ_(j+1)` for `i > j`, where `Δ_k` is the leading principal
minor of size `k`; these are the record's formulas with indices shifted by one. -/

namespace Catalogue

open OpenTanuki

/-- The LU factorization `X = LU` of an `n × n` matrix `X` over a field `F`, with `L` unit lower
triangular and `U` upper triangular: the entries of `L - I + U` in row-major order, `u_ij` on and
above the diagonal and `l_ij` below it, as rational functions of the entries of `X` in row-major
order. -/
noncomputable def luFactorization (n : ℕ) (F : Type*) [Field F] :
    Fin (n * n) → StraightLine.Division.RatFun (n * n) F :=
  let X : Matrix (Fin n) (Fin n) (StraightLine.Division.RatFun (n * n) F) :=
    Matrix.of fun i j => StraightLine.Division.vars (n * n) F (finProdFinEquiv (i, j))
  vecOfMatrix (Matrix.of fun i j =>
    if i ≤ j then borderedMinor X i i j / leadingMinor X i i.2.le
    else borderedMinor X j i j / leadingMinor X (j + 1) j.2)

end Catalogue
