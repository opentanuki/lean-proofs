import Catalogue.RestrictedEnvelopingAlgebrasSl2
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.NonassociativeBounds

/-! Multiplication in the restricted enveloping algebra `u(sl_2)`, of dimension `p^3`, has tensor
rank at most the square of its dimension: one product for each pair of basis elements. -/

namespace RestrictedEnvelopingAlgebrasSl2.R004562
open OpenTanuki Catalogue

theorem main (p : ℕ) (F : Type) [Field F] [IsAlgClosed F] [CharP F p] :
    OpenTanuki.bilinearRank (Catalogue.restrictedSl2EnvelopingMultiplication p F) ≤ (p ^ 6) := by
  refine (Phase1.algebraRank_structAlg _).trans_le ((tensorRank_le_mul_left _).trans_eq ?_)
  ring

end RestrictedEnvelopingAlgebrasSl2.R004562