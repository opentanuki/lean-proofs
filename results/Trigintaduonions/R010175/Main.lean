import Catalogue.RankHelpers.CayleyDicksonCrossProducts
import Catalogue.Trigintaduonions
import Catalogue.RankHelpers.FiniteInstances

namespace Trigintaduonions.R010175
open OpenTanuki Catalogue

theorem main (R : Type) [CommRing R] [StrongRankCondition R] :
    OpenTanuki.bilinearRank (Catalogue.pureTrigintaduonionCrossProduct R) ≤ 930 := by
  exact (CayleyDicksonAlgebras.bilinearRank_crossProduct_le 5 R).trans (by norm_num)

end Trigintaduonions.R010175