import Catalogue.RankHelpers.CayleyDicksonCrossProducts
import Catalogue.Trigintaduonions

/-! Over every commutative ring with the strong rank condition, the cross product of pure
trigintaduonions has tensor rank at most `930 = 31 · 30`: one product for each pair of distinct
imaginary basis elements, since the cross product of an imaginary basis element with itself
vanishes. -/

namespace Trigintaduonions.R010175

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the cross product of pure
trigintaduonions has tensor rank at most `930`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (pureTrigintaduonionCrossProduct R) ≤ 930 :=
  (CayleyDicksonAlgebras.bilinearRank_crossProduct_le 5 R).trans (by norm_num)

end Trigintaduonions.R010175
