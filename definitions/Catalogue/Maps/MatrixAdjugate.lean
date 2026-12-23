import Catalogue.MatrixAlgebras

/-! The matrix adjugate: M001101 (Matrix adjugate), defined through Mathlib's `Matrix.adjugate`;
`matrixAdjugate_eq` writes its entries as the record's signed minors. -/

namespace Catalogue

open OpenTanuki MvPolynomial

/-- The adjugate of an `n × n` matrix `X` over `R`, the transpose of its matrix of cofactors with
`adj(X)_ij = (-1)^(i+j) det(X_(j,i))` for `n ≥ 2` and the `1 × 1` identity for `n = 1`: its entries
in row-major order as polynomials in the entries of `X` in row-major order. -/
noncomputable def matrixAdjugate (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n) → MvPolynomial (Fin (n * n)) R :=
  vecOfMatrix (Matrix.of fun i j => X (finProdFinEquiv (i, j))).adjugate

/-- For `n ≥ 2` written as `m + 1`, the entry `(i, j)` of the adjugate is `(-1)^(i+j)` times the
determinant of the matrix obtained from `X` by deleting row `j` and column `i`. -/
theorem matrixAdjugate_eq (m : ℕ) (R : Type*) [CommRing R] (i j : Fin (m + 1)) :
    matrixAdjugate (m + 1) R (finProdFinEquiv (i, j)) =
      (-1) ^ ((i : ℕ) + j) * ((Matrix.of fun i j => X (finProdFinEquiv (i, j))).submatrix
        j.succAbove i.succAbove : Matrix (Fin m) (Fin m) (MvPolynomial (Fin _) R)).det := by
  rw [matrixAdjugate, vecOfMatrix, Equiv.symm_apply_apply,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  show (-1) ^ ((j : ℕ) + i) * _ = _
  rw [Nat.add_comm (j : ℕ)]

end Catalogue
