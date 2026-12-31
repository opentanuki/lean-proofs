import Catalogue.RankHelpers.CayleyDicksonCrossProducts
import Catalogue.Sedenions
import Catalogue.RankHelpers.FiniteInstances

namespace Sedenions.R010168
open OpenTanuki Catalogue

theorem main (R : Type) [Field R] :
    15 ≤ OpenTanuki.bilinearRank (Catalogue.pureSedenionCrossProduct R) := by
  exact CayleyDicksonAlgebras.le_bilinearRank_crossProduct 4 (by norm_num) R

end Sedenions.R010168