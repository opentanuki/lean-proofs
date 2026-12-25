import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Pentarnions

/-! Over every commutative ring `R` with the strong rank condition, pentarnion multiplication has
tensor rank at most the square of the dimension five of the algebra: expanding both factors in the
basis writes the product with one multiplication for each pair of basis elements. -/

namespace Pentarnions.R007019

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, pentarnion multiplication has
tensor rank at most `25`: one product for each pair of basis elements. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (pentarnionMultiplication R) ≤ 25 := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := Pentarnions R)
  rw [finrank_eq_of_basis (Pentarnions.basis R)] at h
  exact le_of_le_of_eq h (by norm_num)

end Pentarnions.R007019
