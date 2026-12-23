import OpenTanuki.Catalogue.SignedPattern
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a straight-line program computes the Lie bracket of the Heisenberg
algebra of dimension `3` with at most `3` operations: `2` products and `1` subtractions and
additions. -/

namespace HeisenbergLieAlgebras.R004777

open OpenTanuki StraightLine

/-- Over the complex numbers, the total complexity of the Lie bracket of the Heisenberg algebra of
dimension `3` is at most `3`. -/
theorem main :
    totalComplexity (Tensor.ofSigns (heisenbergSigns 1) : Tensor _ _ _ ℂ).bilinearPolynomial ≤ 3 :=
  totalComplexity_ofSigns_le _ (by decide) _ (by decide)

end HeisenbergLieAlgebras.R004777
