import Catalogue.RankHelpers.CayleyDicksonCrossProducts
import Catalogue.Octonions
import Catalogue.RankHelpers.FiniteInstances

namespace Octonions.R010163
open OpenTanuki Catalogue

theorem main (R : Type) [Field R] :
    7 ≤ OpenTanuki.bilinearRank (Catalogue.pureOctonionCrossProduct R) := by
  exact CayleyDicksonAlgebras.le_bilinearRank_crossProduct 3 (by norm_num) R

end Octonions.R010163