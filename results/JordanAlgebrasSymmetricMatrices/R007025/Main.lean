import OpenTanuki.Algebra.NaiveBounds
import Catalogue.JordanAlgebrasSymmetricMatrices

/-! Over every field in which `2` is invertible, the Jordan product of symmetric matrices of size
`n` has tensor rank at most the square of the dimension `n (n + 1) / 2` of the algebra: expanding
both factors in the basis writes the product with one multiplication for each pair of basis
elements. -/

namespace JordanAlgebrasSymmetricMatrices.R007025

open OpenTanuki Catalogue Module

/-- Over every field in which `2` is invertible, the Jordan product of symmetric matrices of size
`n` has tensor rank at most `(n * (n + 1) / 2) ^ 2`: one product for each pair of basis elements. -/
theorem main (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    bilinearRank (symmetricMatrixJordanProduct n F) ≤ (n * (n + 1) / 2) ^ 2 := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := JordanAlgebrasSymmetricMatrices n F)
  rw [finrank_eq_of_basis (JordanAlgebrasSymmetricMatrices.basis n F)] at h
  exact le_of_le_of_eq h (sq _).symm

end JordanAlgebrasSymmetricMatrices.R007025
