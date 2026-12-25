import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.JordanAlgebrasComplexHermitianMatrices

/-! Over every field in which `2 ≠ 0`, the Jordan product of the Hermitian matrices of size `n` over
`F[i]` has tensor rank at least its dimension `n^2`. The algebra is unital, so the products with the
identity already give every element, and the values of the product span the whole algebra; no
associativity is used. -/

namespace JordanAlgebrasComplexHermitianMatrices.R007002

open OpenTanuki Catalogue Module

/-- Over every field in which `2 ≠ 0`, the Jordan product of the Hermitian matrices of size `n` over
`F[i]` has tensor rank at least `n ^ 2`: the Jordan algebra `H_n(F[i])` of Hermitian matrices of
size `n` over `F[i]` is unital of dimension `n^2`, so every element is the product of the identity
with itself. -/
theorem main (n : ℕ) (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    n ^ 2 ≤ bilinearRank (hermitianMatrixJordanProduct n F) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (JordanAlgebrasComplexHermitianMatrices.isUnital n F h2)
  rw [finrank_eq_of_basis (JordanAlgebrasComplexHermitianMatrices.basis n F)] at h
  exact le_of_eq_of_le (by ring) h

end JordanAlgebrasComplexHermitianMatrices.R007002
