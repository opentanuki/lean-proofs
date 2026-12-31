import Catalogue.RankHelpers.CayleyDicksonCrossProducts
import Catalogue.Octonions
import Catalogue.RankHelpers.FiniteInstances

namespace Octonions.R010164
open OpenTanuki Catalogue

theorem main (R : Type) [CommRing R] [StrongRankCondition R] :
    OpenTanuki.bilinearRank (Catalogue.pureOctonionCrossProduct R) ≤ 42 := by
  exact (CayleyDicksonAlgebras.bilinearRank_crossProduct_le 3 R).trans (by norm_num)

end Octonions.R010164