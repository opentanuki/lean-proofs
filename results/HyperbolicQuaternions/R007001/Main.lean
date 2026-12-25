import OpenTanuki.Algebra.NaiveBounds
import Catalogue.HyperbolicQuaternions

/-! Over every commutative ring `R` with the strong rank condition, hyperbolic quaternion
multiplication has tensor rank at most the square of the dimension four of the algebra: expanding
both factors in the basis writes the product with one multiplication for each pair of basis
elements. -/

namespace HyperbolicQuaternions.R007001

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, hyperbolic quaternion
multiplication has tensor rank at most `16`: one product for each pair of basis elements. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (hyperbolicQuaternionMultiplication R) ≤ 16 := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := HyperbolicQuaternions R)
  rw [finrank_eq_of_basis (HyperbolicQuaternions.basis R)] at h
  exact le_of_le_of_eq h (by norm_num)

end HyperbolicQuaternions.R007001
