import Catalogue.RestrictedEnvelopingAlgebrasSl2
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities

/-! Multiplication in the restricted enveloping algebra `u(sl_2)`, of dimension `p^3`, has border rank at most `p^6`: border rank is at most tensor rank, and a tensor in `F^d ⊗ F^d ⊗ F^d` has rank at most `d^2`, one product for each pair of basis elements. -/

namespace RestrictedEnvelopingAlgebrasSl2.R004563
open OpenTanuki Catalogue

theorem main (p : ℕ) (F : Type) [Field F] [IsAlgClosed F] [CharP F p] :
    OpenTanuki.bilinearBorderRank (Catalogue.restrictedSl2EnvelopingMultiplication p F) ≤ (p ^ 6) := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans_le ?_
  refine (borderRank_le_tensorRank _).trans ((tensorRank_le_mul_left _).trans (le_of_eq ?_))
  ring

end RestrictedEnvelopingAlgebrasSl2.R004563