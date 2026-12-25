import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.JordanAlgebrasQuaternionHermitianMatrices

/-! Over every field in which `2 ≠ 0`, the Jordan product of the quaternion Hermitian matrices of
size `n` has tensor rank at least its dimension `n (2 n - 1)`. The algebra is unital, so the
products with the identity already give every element, and the values of the product span the whole
algebra; no associativity is used. -/

namespace JordanAlgebrasQuaternionHermitianMatrices.R007020

open OpenTanuki Catalogue Module

/-- Over every field in which `2 ≠ 0`, the Jordan product of the quaternion Hermitian matrices of
size `n` has tensor rank at least `n * (2 * n - 1)`: the Jordan algebra `H_n(ℍ_F)` of quaternion
Hermitian matrices of size `n` is unital of dimension `n (2 n - 1)`, so every element is the product
of the identity with itself. -/
theorem main (n : ℕ) (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    n * (2 * n - 1) ≤ bilinearRank (quaternionHermitianMatrixJordanProduct n F) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (JordanAlgebrasQuaternionHermitianMatrices.isUnital n F h2)
  rw [finrank_eq_of_basis (JordanAlgebrasQuaternionHermitianMatrices.basis n F)] at h
  exact h

end JordanAlgebrasQuaternionHermitianMatrices.R007020
