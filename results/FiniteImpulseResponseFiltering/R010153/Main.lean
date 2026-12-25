import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.FiniteImpulseResponseFiltering

/-! Over every commutative ring with the strong rank condition, finite impulse response filtering
with `r` taps and `m` outputs has tensor rank at most `rm`, the product of the number of taps and
the number of outputs. -/

namespace FiniteImpulseResponseFiltering.R010153

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, finite impulse response
filtering `F(m, r)` has tensor rank at most `r * m`. -/
theorem main (m r : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (finiteImpulseResponseFiltering m r R) ≤ r * m :=
  bilinearRank_pi_le_mul_output _

end FiniteImpulseResponseFiltering.R010153
