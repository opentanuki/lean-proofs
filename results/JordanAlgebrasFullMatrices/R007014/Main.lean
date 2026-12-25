import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.JordanAlgebrasFullMatrices

/-! Over every field in which `2` is invertible, the Jordan product of square matrices of size `n`
has tensor rank at least its dimension `n^2`. The algebra is unital, so the products with the
identity already give every element, and the values of the product span the whole algebra; no
associativity is used. -/

namespace JordanAlgebrasFullMatrices.R007014

open OpenTanuki Catalogue Module

/-- Over every field in which `2` is invertible, the Jordan product of square matrices of size `n`
has tensor rank at least `n ^ 2`: the special Jordan algebra `M_n(F)^+` of square matrices of size
`n` is unital of dimension `n^2`, so every element is the product of the identity with itself. -/
theorem main (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    n ^ 2 ≤ bilinearRank (matrixJordanProduct n F) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (JordanAlgebrasFullMatrices.isUnital n F)
  rw [finrank_eq_of_basis (JordanAlgebrasFullMatrices.basis n F)] at h
  exact le_of_eq_of_le (by ring) h

end JordanAlgebrasFullMatrices.R007014
