import OpenTanuki.Catalogue.SignedPattern
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a straight-line program computes the multiplication of `FQ/J²` for the
Kronecker quiver, with two arrows from vertex `0` to vertex `1` with at most `8` operations: one
product for each vertex, and two products and one addition for each arrow. -/

namespace RadicalSquareZeroPathAlgebras.R004855

open OpenTanuki StraightLine

/-- Over the complex numbers, the total complexity of the multiplication of `FQ/J²` for the
Kronecker quiver, with two arrows from vertex `0` to vertex `1` is at most `8`. -/
theorem main : totalComplexity
    (Tensor.ofSigns (pathSquareZeroSigns 2 2 ![0, 0] ![1, 1]) : Tensor _ _ _ ℂ).bilinearPolynomial ≤
      8 :=
  totalComplexity_ofSigns_le _ (by decide) _ (by decide)

end RadicalSquareZeroPathAlgebras.R004855
