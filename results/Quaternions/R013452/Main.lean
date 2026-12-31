import Catalogue.Quaternions
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.ResidueFieldTransfer

/-! The quaternions are a unital algebra with a basis of four elements, so over every nonzero
commutative ring their multiplication has tensor rank at least four. -/

namespace Quaternions.R013452
open OpenTanuki Catalogue

theorem main (R : Type) [CommRing R] [StrongRankCondition R] :
    4 ≤ OpenTanuki.bilinearRank (Catalogue.quaternionMultiplication R) := by
  exact OpenTanuki.Phase1.le_algebraRank_of_left_unit (Quaternions.basis R) 1 one_mul

end Quaternions.R013452