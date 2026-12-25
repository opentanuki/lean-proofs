import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.HermitianJordanAlgebrasRankThree

/-! Over every field in which `2 ≠ 0`, the Jordan product of the Hermitian `3 × 3` matrices over the
composition algebra of dimension `m` has tensor rank at least its dimension `3 + 3 m`. The algebra
is unital, so the products with the identity already give every element, and the values of the
product span the whole algebra; no associativity is used. -/

namespace HermitianJordanAlgebrasRankThree.R007004

open OpenTanuki Catalogue Module

/-- Over every field in which `2 ≠ 0`, the Jordan product of the Hermitian `3 × 3` matrices over the
composition algebra of dimension `m` has tensor rank at least `3 + 3 * m`: the Jordan algebra
`H_3(A)` of Hermitian `3 × 3` matrices over the composition algebra `A` of dimension `m` is unital
of dimension `3 + 3 m`, so every element is the product of the identity with itself. -/
theorem main (m : ℕ) (F : Type*) [Field F] (hm : 0 < m) (h2 : (2 : F) ≠ 0) :
    3 + 3 * m ≤ bilinearRank (hermitianRankThreeJordanProduct m F) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (HermitianJordanAlgebrasRankThree.isUnital hm h2)
  rw [finrank_eq_of_basis (HermitianJordanAlgebrasRankThree.basis m F)] at h
  exact h

end HermitianJordanAlgebrasRankThree.R007004
