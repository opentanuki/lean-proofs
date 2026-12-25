import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.So3IrreducibleRepresentations

/-! Over the real numbers, the real orthonormal Clebsch-Gordan tensor `V_l × V_m \to V_k` of SO(3)
has tensor rank at most `(2l+1)(2m+1)`, one product for each pair of basis vectors. -/

namespace So3IrreducibleRepresentations.R010132

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over `ℝ`, the real orthonormal Clebsch-Gordan tensor of SO(3) has tensor rank at most
`(2 * l + 1) * (2 * m + 1)`. -/
theorem main (l m k : ℕ) :
    bilinearRank (so3RealClebschGordanTensor l m k) ≤ (2 * l + 1) * (2 * m + 1) :=
  bilinearRank_pi_le_mul _

end So3IrreducibleRepresentations.R010132
