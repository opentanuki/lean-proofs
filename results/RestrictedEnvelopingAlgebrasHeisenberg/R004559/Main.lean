import Catalogue.RestrictedEnvelopingAlgebrasHeisenberg
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities

/-! Multiplication in the restricted enveloping algebra `u(h_{2m+1})`, of dimension `p^{2m+1}`, has border rank at most `p^{4m+2}`: border rank is at most tensor rank, and a tensor in `F^d ⊗ F^d ⊗ F^d` has rank at most `d^2`, one product for each pair of basis elements. -/

namespace RestrictedEnvelopingAlgebrasHeisenberg.R004559
open OpenTanuki Catalogue

theorem main (m p : ℕ) (F : Type) [Field F] [IsAlgClosed F] [CharP F p] :
    OpenTanuki.bilinearBorderRank (Catalogue.restrictedHeisenbergEnvelopingMultiplication m p F) ≤ (p ^ (4 * m + 2)) := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans_le ?_
  refine (borderRank_le_tensorRank _).trans ((tensorRank_le_mul_left _).trans (le_of_eq ?_))
  ring

end RestrictedEnvelopingAlgebrasHeisenberg.R004559