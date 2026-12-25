import OpenTanuki.Algebra.NaiveBounds
import Catalogue.SpecialLinearLieAlgebras

/-! Over every field, the bracket of the special linear Lie algebra `sl_n(F)` has tensor rank at
most the square of the dimension `n * n - 1` of the algebra: expanding both factors in the basis
writes the map with one product for each pair of basis elements. -/

namespace SpecialLinearLieAlgebras.R007052

open OpenTanuki Catalogue Module

/-- Over every field, the bracket of the special linear Lie algebra `sl_n(F)` has tensor rank at
most `(n * n - 1) ^ 2`: one product for each pair of basis elements. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (specialLinearLieBracket n F) ≤ (n * n - 1) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (specialLinearLieBracket n F)
  rw [finrank_eq_of_basis (SpecialLinearLieAlgebras.basis n F)] at h
  exact le_of_le_of_eq h (sq _).symm

end SpecialLinearLieAlgebras.R007052
