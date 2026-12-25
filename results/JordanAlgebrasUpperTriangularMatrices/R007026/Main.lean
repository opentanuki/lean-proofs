import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.JordanAlgebrasUpperTriangularMatrices

/-! Over every field in which `2` is invertible, the Jordan product of upper triangular matrices of
size `n` has tensor rank at least its dimension `n (n + 1) / 2`. The algebra is unital, so the
products with the identity already give every element, and the values of the product span the whole
algebra; no associativity is used. -/

namespace JordanAlgebrasUpperTriangularMatrices.R007026

open OpenTanuki Catalogue Module

/-- Over every field in which `2` is invertible, the Jordan product of upper triangular matrices of
size `n` has tensor rank at least `n * (n + 1) / 2`: the Jordan algebra `T_n(F)^+` of upper
triangular matrices of size `n` is unital of dimension `n (n + 1) / 2`, so every element is the
product of the identity with itself. -/
theorem main (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    n * (n + 1) / 2 ≤ bilinearRank (triangularJordanProduct n F) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (JordanAlgebrasUpperTriangularMatrices.isUnital n F)
  rw [finrank_eq_of_basis (JordanAlgebrasUpperTriangularMatrices.basis n F)] at h
  exact h

end JordanAlgebrasUpperTriangularMatrices.R007026
