import OpenTanuki.Catalogue.SignedPattern
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a straight-line program computes the Lie bracket of the Heisenberg
algebra of dimension `5` with at most `7` operations: `4` products and `3` subtractions and
additions. -/

namespace HeisenbergLieAlgebras.R004782

open OpenTanuki StraightLine

/-- Over the complex numbers, the total complexity of the Lie bracket of the Heisenberg algebra of
dimension `5` is at most `7`. -/
theorem main :
    totalComplexity (Tensor.ofSigns (heisenbergSigns 2) : Tensor _ _ _ ℂ).bilinearPolynomial ≤ 7 :=
  totalComplexity_ofSigns_le _ (by decide) _ (by decide)

end HeisenbergLieAlgebras.R004782
