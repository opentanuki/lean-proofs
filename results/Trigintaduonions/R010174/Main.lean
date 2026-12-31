import Catalogue.RankHelpers.CayleyDicksonCrossProducts
import Catalogue.Trigintaduonions
import Catalogue.RankHelpers.FiniteInstances

namespace Trigintaduonions.R010174
open OpenTanuki Catalogue

theorem main (R : Type) [Field R] :
    31 ≤ OpenTanuki.bilinearRank (Catalogue.pureTrigintaduonionCrossProduct R) := by
  exact CayleyDicksonAlgebras.le_bilinearRank_crossProduct 5 (by norm_num) R

end Trigintaduonions.R010174