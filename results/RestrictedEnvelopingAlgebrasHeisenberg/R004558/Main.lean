import Catalogue.RestrictedEnvelopingAlgebrasHeisenberg
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.NonassociativeBounds

/-! Multiplication in the restricted enveloping algebra `u(h_{2m+1})`, of dimension `p^(2m+1)`, has
tensor rank at most the square of its dimension: one product for each pair of basis elements. -/

namespace RestrictedEnvelopingAlgebrasHeisenberg.R004558
open OpenTanuki Catalogue

theorem main (m p : ℕ) (F : Type) [Field F] [IsAlgClosed F] [CharP F p] :
    OpenTanuki.bilinearRank (Catalogue.restrictedHeisenbergEnvelopingMultiplication m p F) ≤ (p ^ (4 * m + 2)) := by
  refine (Phase1.algebraRank_structAlg _).trans_le ((tensorRank_le_mul_left _).trans_eq ?_)
  rw [← pow_add]
  ring_nf

end RestrictedEnvelopingAlgebrasHeisenberg.R004558