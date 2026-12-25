import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.TwoDimensionalFiniteImpulseResponseFiltering

/-! Over every commutative ring with the strong rank condition, two-dimensional finite impulse
response filtering with an `r × s` filter and `m × n` outputs has tensor rank at most `rsmn`, the
product of the number of taps and the number of outputs. -/

namespace TwoDimensionalFiniteImpulseResponseFiltering.R010154

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, two-dimensional filtering with
an `r × s` filter and `m × n` outputs has tensor rank at most `r * s * m * n`. -/
theorem main (m n r s : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (twoDimensionalFiniteImpulseResponseFiltering m n r s R) ≤ r * s * m * n :=
  (bilinearRank_pi_le_mul_output _).trans_eq (by ring)

end TwoDimensionalFiniteImpulseResponseFiltering.R010154
