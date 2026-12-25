import OpenTanuki.Algebra.NaiveBounds
import Catalogue.FiliformLieAlgebrasM2

/-! Over every field, the bracket of the filiform Lie algebra `m_2(n)` has tensor rank at most the
square of the dimension `n` of the algebra: expanding both factors in the basis writes the map with
one product for each pair of basis elements. -/

namespace FiliformLieAlgebrasM2.R007037

open OpenTanuki Catalogue Module

/-- Over every field, the bracket of the filiform Lie algebra `m_2(n)` has tensor rank at most `n ^
2`: one product for each pair of basis elements. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (filiformLieBracketM2 n F) ≤ n ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (filiformLieBracketM2 n F)
  rw [finrank_eq_of_basis (FiliformLieAlgebrasM2.basis n F)] at h
  exact le_of_le_of_eq h (sq _).symm

end FiliformLieAlgebrasM2.R007037
