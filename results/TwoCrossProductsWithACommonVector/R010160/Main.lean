import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.TwoCrossProductsWithACommonVector

/-! Over every commutative ring with the strong rank condition, the pair of cross products
`(u × v, u × w)` of vectors in `R^3` has tensor rank at most `18 = 3 · 6`, the product of the
dimensions of its two inputs. -/

namespace TwoCrossProductsWithACommonVector.R010160

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the pair of cross products with
a common vector has tensor rank at most `18`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] : bilinearRank (twoCrossProductsWithACommonVector R) ≤ 18 :=
  bilinearRank_pi_le_mul _

end TwoCrossProductsWithACommonVector.R010160
