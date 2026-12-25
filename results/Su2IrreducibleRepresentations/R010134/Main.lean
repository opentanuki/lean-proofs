import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Su2IrreducibleRepresentations

/-! Over the real numbers, the Condon-Shortley Clebsch-Gordan tensor of SU(2) for doubled spins `a`,
`b`, and `c` has tensor rank at most `(a+1)(b+1)`, the product of the dimensions of its inputs. -/

namespace Su2IrreducibleRepresentations.R010134

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over `ℝ`, the Condon-Shortley Clebsch-Gordan tensor of SU(2) has tensor rank at most
`(a + 1) * (b + 1)`. -/
theorem main (a b c : ℕ) :
    bilinearRank (su2CondonShortleyClebschGordanTensor a b c) ≤ (a + 1) * (b + 1) :=
  bilinearRank_pi_le_mul _

end Su2IrreducibleRepresentations.R010134
