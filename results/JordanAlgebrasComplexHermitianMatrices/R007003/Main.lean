import OpenTanuki.Algebra.NaiveBounds
import Catalogue.JordanAlgebrasComplexHermitianMatrices

/-! Over every field, the Jordan product of the Hermitian matrices of size `n` over `F[i]` has
tensor rank at most the square of the dimension `n^2` of the algebra: expanding both factors in the
basis writes the product with one multiplication for each pair of basis elements. -/

namespace JordanAlgebrasComplexHermitianMatrices.R007003

open OpenTanuki Catalogue Module

/-- Over every field, the Jordan product of the Hermitian matrices of size `n` over `F[i]` has
tensor rank at most `(n ^ 2) ^ 2`: one product for each pair of basis elements. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (hermitianMatrixJordanProduct n F) ≤ (n ^ 2) ^ 2 := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := JordanAlgebrasComplexHermitianMatrices n F)
  rw [finrank_eq_of_basis (JordanAlgebrasComplexHermitianMatrices.basis n F)] at h
  exact le_of_le_of_eq h (by ring)

end JordanAlgebrasComplexHermitianMatrices.R007003
