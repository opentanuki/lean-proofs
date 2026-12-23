import OpenTanuki.Catalogue.SignedPattern
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a straight-line program computes the multiplication of `R[x₁, …,
x_3]/(x₁, …, x_3)²` with at most `10` operations: `7` products and `3` additions. -/

namespace TotalDegreeTruncatedPolynomialAlgebras.R004052

open OpenTanuki StraightLine

/-- Over the complex numbers, the total complexity of the multiplication of `R[x₁, …, x_3]/(x₁, …,
x_3)²` is at most `10`. -/
theorem main :
    totalComplexity (Tensor.ofSigns (truncLinearSigns 3) : Tensor _ _ _ ℂ).bilinearPolynomial ≤
      10 :=
  totalComplexity_ofSigns_le _ (by decide) _ (by decide)

end TotalDegreeTruncatedPolynomialAlgebras.R004052
