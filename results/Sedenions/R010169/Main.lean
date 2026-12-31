import Catalogue.RankHelpers.CayleyDicksonCrossProducts
import Catalogue.Sedenions
import Catalogue.RankHelpers.FiniteInstances

namespace Sedenions.R010169
open OpenTanuki Catalogue

theorem main (R : Type) [CommRing R] [StrongRankCondition R] :
    OpenTanuki.bilinearRank (Catalogue.pureSedenionCrossProduct R) ≤ 210 := by
  exact (CayleyDicksonAlgebras.bilinearRank_crossProduct_le 4 R).trans (by norm_num)

end Sedenions.R010169