import Catalogue.RestrictedEnvelopingAlgebrasSl2
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Bilinear.Quantities

/-! A quadratic algorithm for multiplication in the restricted enveloping algebra `u(sl_2)`, of
dimension `p^3`, needs at most `p^6` products: its tensor rank is at most the square of the
dimension, and each term of a decomposition is one product. -/

namespace RestrictedEnvelopingAlgebrasSl2.R004566
open OpenTanuki Catalogue

theorem main (p : ℕ) (F : Type) [Field F] [IsAlgClosed F] [CharP F p] :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.restrictedSl2EnvelopingMultiplication p F)) ≤ (p ^ 6) := by
  refine (quadraticComplexity_bilinearPolynomials_le_bilinearRank _).trans ?_
  refine (Phase1.algebraRank_structAlg _).trans_le ((tensorRank_le_mul_left _).trans_eq ?_)
  ring

end RestrictedEnvelopingAlgebrasSl2.R004566