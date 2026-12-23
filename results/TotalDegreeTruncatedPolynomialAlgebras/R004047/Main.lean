import OpenTanuki.Catalogue.SignedPattern
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a straight-line program computes the multiplication of `R[x₁, …,
x_2]/(x₁, …, x_2)²` with at most `7` operations: `5` products and `2` additions. -/

namespace TotalDegreeTruncatedPolynomialAlgebras.R004047

open OpenTanuki StraightLine

/-- Over the complex numbers, the total complexity of the multiplication of `R[x₁, …, x_2]/(x₁, …,
x_2)²` is at most `7`. -/
theorem main :
    totalComplexity (Tensor.ofSigns (truncLinearSigns 2) : Tensor _ _ _ ℂ).bilinearPolynomial ≤ 7 :=
  totalComplexity_ofSigns_le _ (by decide) _ (by decide)

end TotalDegreeTruncatedPolynomialAlgebras.R004047
