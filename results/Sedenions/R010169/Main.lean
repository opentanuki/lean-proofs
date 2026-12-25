import Catalogue.RankHelpers.CayleyDicksonCrossProducts
import Catalogue.Sedenions

/-! Over every commutative ring with the strong rank condition, the cross product of pure sedenions
has tensor rank at most `210 = 15 · 14`: one product for each pair of distinct imaginary basis
elements, since the cross product of an imaginary basis element with itself vanishes. -/

namespace Sedenions.R010169

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the cross product of pure
sedenions has tensor rank at most `210`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (pureSedenionCrossProduct R) ≤ 210 :=
  (CayleyDicksonAlgebras.bilinearRank_crossProduct_le 4 R).trans (by norm_num)

end Sedenions.R010169
