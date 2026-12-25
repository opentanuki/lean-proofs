import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.LinearCrossCorrelation

/-! Over every commutative ring with the strong rank condition, the linear cross-correlation of
sequences of lengths `m` and `n` has tensor rank at most `mn`, the product of the dimensions of the
two inputs. -/

namespace LinearCrossCorrelation.R010151

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the linear cross-correlation has
tensor rank at most `m * n`. -/
theorem main (m n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (linearCrossCorrelation m n R) ≤ m * n :=
  bilinearRank_pi_le_mul _

end LinearCrossCorrelation.R010151
