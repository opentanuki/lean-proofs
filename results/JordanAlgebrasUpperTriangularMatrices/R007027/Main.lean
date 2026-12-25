import OpenTanuki.Algebra.NaiveBounds
import Catalogue.JordanAlgebrasUpperTriangularMatrices

/-! Over every field in which `2` is invertible, the Jordan product of upper triangular matrices of
size `n` has tensor rank at most the square of the dimension `n (n + 1) / 2` of the algebra:
expanding both factors in the basis writes the product with one multiplication for each pair of
basis elements. -/

namespace JordanAlgebrasUpperTriangularMatrices.R007027

open OpenTanuki Catalogue Module

/-- Over every field in which `2` is invertible, the Jordan product of upper triangular matrices of
size `n` has tensor rank at most `(n * (n + 1) / 2) ^ 2`: one product for each pair of basis
elements. -/
theorem main (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    bilinearRank (triangularJordanProduct n F) ≤ (n * (n + 1) / 2) ^ 2 := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := JordanAlgebrasUpperTriangularMatrices n F)
  rw [finrank_eq_of_basis (JordanAlgebrasUpperTriangularMatrices.basis n F)] at h
  exact le_of_le_of_eq h (sq _).symm

end JordanAlgebrasUpperTriangularMatrices.R007027
