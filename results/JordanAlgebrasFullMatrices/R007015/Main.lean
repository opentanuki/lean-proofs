import OpenTanuki.Algebra.NaiveBounds
import Catalogue.JordanAlgebrasFullMatrices

/-! Over every field in which `2` is invertible, the Jordan product of square matrices of size `n`
has tensor rank at most the square of the dimension `n^2` of the algebra: expanding both factors in
the basis writes the product with one multiplication for each pair of basis elements. -/

namespace JordanAlgebrasFullMatrices.R007015

open OpenTanuki Catalogue Module

/-- Over every field in which `2` is invertible, the Jordan product of square matrices of size `n`
has tensor rank at most `(n ^ 2) ^ 2`: one product for each pair of basis elements. -/
theorem main (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    bilinearRank (matrixJordanProduct n F) ≤ (n ^ 2) ^ 2 := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := JordanAlgebrasFullMatrices n F)
  rw [finrank_eq_of_basis (JordanAlgebrasFullMatrices.basis n F)] at h
  exact le_of_le_of_eq h (by ring)

end JordanAlgebrasFullMatrices.R007015
