import OpenTanuki.Algebra.NaiveBounds
import Catalogue.SplitQuaternions

/-! Over every commutative ring `R` with the strong rank condition, multiplication in the split
quaternions `ℍˢ_R` has tensor rank at most `16`: one product for each pair of basis elements of the
algebra, which has dimension `4`. -/

namespace SplitQuaternions.R008054

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, multiplication in the split
quaternions `ℍˢ_R` has tensor rank at most `16`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (splitQuaternionMultiplication R) ≤ 4 * 4 := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := SplitQuaternions R)
  rw [finrank_eq_of_basis (Catalogue.SplitQuaternions.basis R)] at h
  exact h

end SplitQuaternions.R008054
