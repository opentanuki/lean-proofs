import Catalogue.RankHelpers.CayleyDicksonCrossProducts
import Catalogue.Octonions

/-! Over every commutative ring with the strong rank condition, the cross product of pure octonions
has tensor rank at most `42 = 7 · 6`: one product for each pair of distinct imaginary basis
elements, since the cross product of an imaginary basis element with itself vanishes. -/

namespace Octonions.R010164

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the cross product of pure
octonions has tensor rank at most `42`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (pureOctonionCrossProduct R) ≤ 42 :=
  (CayleyDicksonAlgebras.bilinearRank_crossProduct_le 3 R).trans (by norm_num)

end Octonions.R010164
