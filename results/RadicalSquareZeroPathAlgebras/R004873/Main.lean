import OpenTanuki.Catalogue.SignedPattern
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a straight-line program computes the multiplication of `FQ/J²` for the
quiver `D_4` with arrows `0 → 1`, `0 → 2`, `0 → 3` outward from the central vertex `0` with at most
`13` operations: one product for each vertex, and two products and one addition for each arrow. -/

namespace RadicalSquareZeroPathAlgebras.R004873

open OpenTanuki StraightLine

/-- Over the complex numbers, the total complexity of the multiplication of `FQ/J²` for the quiver
`D_4` with arrows `0 → 1`, `0 → 2`, `0 → 3` outward from the central vertex `0` is at most `13`. -/
theorem main : totalComplexity
    (Tensor.ofSigns (pathSquareZeroSigns 4 3 ![0, 0, 0] ![1, 2, 3]) :
      Tensor _ _ _ ℂ).bilinearPolynomial ≤ 13 :=
  totalComplexity_ofSigns_le _ (by decide) _ (by decide)

end RadicalSquareZeroPathAlgebras.R004873
