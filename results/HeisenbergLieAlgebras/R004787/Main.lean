import OpenTanuki.Catalogue.SignedPattern
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a straight-line program computes the Lie bracket of the Heisenberg
algebra of dimension `7` with at most `11` operations: `6` products and `5` subtractions and
additions. -/

namespace HeisenbergLieAlgebras.R004787

open OpenTanuki StraightLine

/-- Over the complex numbers, the total complexity of the Lie bracket of the Heisenberg algebra of
dimension `7` is at most `11`. -/
theorem main :
    totalComplexity (Tensor.ofSigns (heisenbergSigns 3) : Tensor _ _ _ ℂ).bilinearPolynomial ≤ 11 :=
  totalComplexity_ofSigns_le _ (by decide) _ (by decide)

end HeisenbergLieAlgebras.R004787
