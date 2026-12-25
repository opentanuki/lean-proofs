import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.Permanent3Polarization

/-! Over every commutative ring with the strong rank condition, the polarization of the `3 × 3`
permanent, a bilinear map from two `3 × 3` matrices to a `3 × 3` matrix, has tensor rank at most
`81 = 9 · 9`. -/

namespace Permanent3Polarization.R010159

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the polarization of the `3 × 3`
permanent has tensor rank at most `81`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] : bilinearRank (permanent3Polarization R) ≤ 81 :=
  bilinearRank_pi_le_mul _

end Permanent3Polarization.R010159
