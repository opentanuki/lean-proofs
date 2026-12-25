import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.So3IrreducibleRepresentations

/-! Over the complex numbers, the Condon-Shortley Clebsch-Gordan tensor `V_l × V_m \to V_k` of SO(3)
has tensor rank at most `(2l+1)(2m+1)`, one product for each pair of basis vectors `|l, \mu_1⟩` and
`|m, \mu_2⟩`. -/

namespace So3IrreducibleRepresentations.R010131

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over `ℂ`, the Condon-Shortley Clebsch-Gordan tensor of SO(3) has tensor rank at most
`(2 * l + 1) * (2 * m + 1)`. -/
theorem main (l m k : ℕ) :
    bilinearRank (so3CondonShortleyClebschGordanTensor l m k) ≤ (2 * l + 1) * (2 * m + 1) :=
  bilinearRank_pi_le_mul _

end So3IrreducibleRepresentations.R010131
