import OpenTanuki.Catalogue.SignedPattern
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a straight-line program computes the multiplication of `R[x₁, …,
x_5]/(x₁, …, x_5)²` with at most `16` operations: `11` products and `5` additions. -/

namespace TotalDegreeTruncatedPolynomialAlgebras.R004062

open OpenTanuki StraightLine

/-- Over the complex numbers, the total complexity of the multiplication of `R[x₁, …, x_5]/(x₁, …,
x_5)²` is at most `16`. -/
theorem main :
    totalComplexity (Tensor.ofSigns (truncLinearSigns 5) : Tensor _ _ _ ℂ).bilinearPolynomial ≤
      16 :=
  totalComplexity_ofSigns_le _ (by decide) _ (by decide)

end TotalDegreeTruncatedPolynomialAlgebras.R004062
