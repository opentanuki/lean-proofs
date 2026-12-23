import OpenTanuki.Catalogue.SignedPattern
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a straight-line program computes the multiplication of `R[x₁, …,
x_4]/(x₁, …, x_4)²` with at most `13` operations: `9` products and `4` additions. -/

namespace TotalDegreeTruncatedPolynomialAlgebras.R004057

open OpenTanuki StraightLine

/-- Over the complex numbers, the total complexity of the multiplication of `R[x₁, …, x_4]/(x₁, …,
x_4)²` is at most `13`. -/
theorem main :
    totalComplexity (Tensor.ofSigns (truncLinearSigns 4) : Tensor _ _ _ ℂ).bilinearPolynomial ≤
      13 :=
  totalComplexity_ofSigns_le _ (by decide) _ (by decide)

end TotalDegreeTruncatedPolynomialAlgebras.R004057
