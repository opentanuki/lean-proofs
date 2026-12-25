import OpenTanuki.Algebra.NaiveBounds
import Catalogue.FiliformLieAlgebrasM1

/-! Over every field, the bracket of the filiform Lie algebra `m_1(2k)` has tensor rank at most the
square of the dimension `2 * k` of the algebra: expanding both factors in the basis writes the map
with one product for each pair of basis elements. -/

namespace FiliformLieAlgebrasM1.R007036

open OpenTanuki Catalogue Module

/-- Over every field, the bracket of the filiform Lie algebra `m_1(2k)` has tensor rank at most `(2
* k) ^ 2`: one product for each pair of basis elements. -/
theorem main (k : ℕ) (F : Type*) [Field F] :
    bilinearRank (filiformLieBracketM1 k F) ≤ (2 * k) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (filiformLieBracketM1 k F)
  rw [finrank_eq_of_basis (FiliformLieAlgebrasM1.basis k F)] at h
  exact le_of_le_of_eq h (sq _).symm

end FiliformLieAlgebrasM1.R007036
