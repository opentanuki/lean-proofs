import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.JordanAlgebrasSymmetricMatrices

/-! Over every field in which `2` is invertible, the Jordan product of symmetric matrices of size
`n` has tensor rank at least its dimension `n (n + 1) / 2`. The algebra is unital, so the products
with the identity already give every element, and the values of the product span the whole algebra;
no associativity is used. -/

namespace JordanAlgebrasSymmetricMatrices.R007024

open OpenTanuki Catalogue Module

/-- Over every field in which `2` is invertible, the Jordan product of symmetric matrices of size
`n` has tensor rank at least `n * (n + 1) / 2`: the Jordan algebra `Sym_n(F)^+` of symmetric
matrices of size `n` is unital of dimension `n (n + 1) / 2`, so every element is the product of the
identity with itself. -/
theorem main (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    n * (n + 1) / 2 ≤ bilinearRank (symmetricMatrixJordanProduct n F) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (JordanAlgebrasSymmetricMatrices.isUnital n F)
  rw [finrank_eq_of_basis (JordanAlgebrasSymmetricMatrices.basis n F)] at h
  exact h

end JordanAlgebrasSymmetricMatrices.R007024
