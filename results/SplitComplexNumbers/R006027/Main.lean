import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.RankHelpers.SplitComplexNumbers
/-! Over every nonzero commutative ring, multiplication in `R[j]/(j^2 - 1)`, for the split-complex
numbers, has tensor rank at most `4`. One product suffices for each of the `4` pairs of basis
elements. -/

namespace SplitComplexNumbers.R006027

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, multiplication in `R[j]/(j^2 - 1)` has tensor rank at most `4`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (splitComplexMultiplication R) ≤ 4 := by
  have h := bilinearRank_le_finrank_mul_finrank (splitComplexMultiplication R)
  rw [finrank_eq_of_basis (SplitComplexNumbers.basis R)] at h
  exact h.trans_eq (by ring)

end SplitComplexNumbers.R006027
