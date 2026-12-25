import OpenTanuki.Algebra.NaiveBounds
import Catalogue.JordanAlgebrasQuaternionHermitianMatrices

/-! Over every field, the Jordan product of the quaternion Hermitian matrices of size `n` has tensor
rank at most the square of the dimension `n (2 n - 1)` of the algebra: expanding both factors in the
basis writes the product with one multiplication for each pair of basis elements. -/

namespace JordanAlgebrasQuaternionHermitianMatrices.R007021

open OpenTanuki Catalogue Module

/-- Over every field, the Jordan product of the quaternion Hermitian matrices of size `n` has tensor
rank at most `(n * (2 * n - 1)) ^ 2`: one product for each pair of basis elements. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (quaternionHermitianMatrixJordanProduct n F) ≤ (n * (2 * n - 1)) ^ 2 := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := JordanAlgebrasQuaternionHermitianMatrices n F)
  rw [finrank_eq_of_basis (JordanAlgebrasQuaternionHermitianMatrices.basis n F)] at h
  exact le_of_le_of_eq h (sq _).symm

end JordanAlgebrasQuaternionHermitianMatrices.R007021
