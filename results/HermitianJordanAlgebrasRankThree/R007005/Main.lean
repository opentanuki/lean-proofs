import OpenTanuki.Algebra.NaiveBounds
import Catalogue.HermitianJordanAlgebrasRankThree

/-! Over every field, the Jordan product of the Hermitian `3 × 3` matrices over the composition
algebra of dimension `m` has tensor rank at most the square of the dimension `3 + 3 m` of the
algebra: expanding both factors in the basis writes the product with one multiplication for each
pair of basis elements. -/

namespace HermitianJordanAlgebrasRankThree.R007005

open OpenTanuki Catalogue Module

/-- Over every field, the Jordan product of the Hermitian `3 × 3` matrices over the composition
algebra of dimension `m` has tensor rank at most `(3 + 3 * m) ^ 2`: one product for each pair of
basis elements. -/
theorem main (m : ℕ) (F : Type*) [Field F] :
    bilinearRank (hermitianRankThreeJordanProduct m F) ≤ (3 + 3 * m) ^ 2 := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := HermitianJordanAlgebrasRankThree m F)
  rw [finrank_eq_of_basis (HermitianJordanAlgebrasRankThree.basis m F)] at h
  exact le_of_le_of_eq h (sq _).symm

end HermitianJordanAlgebrasRankThree.R007005
