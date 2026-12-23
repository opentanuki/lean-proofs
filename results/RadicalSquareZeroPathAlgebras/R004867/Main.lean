import OpenTanuki.Catalogue.SignedPattern
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a straight-line program computes the multiplication of `FQ/J²` for the
fork-oriented quiver `A_3` with at most `9` operations, whether the two arrows point away from the
middle vertex `1`, as `1 → 0` and `1 → 2`, or towards it, as `0 → 1` and `2 → 1`: one product for
each vertex, and two products and one addition for each arrow. -/

namespace RadicalSquareZeroPathAlgebras.R004867

open OpenTanuki StraightLine

/-- Over the complex numbers, the total complexity of the multiplication of `FQ/J²` is at most `9`
for both fork orientations of `A_3`, with the arrows `1 → 0`, `1 → 2` and with the arrows `0 → 1`,
`2 → 1`. -/
theorem main :
    totalComplexity (Tensor.ofSigns (pathSquareZeroSigns 3 2 ![1, 1] ![0, 2]) :
      Tensor _ _ _ ℂ).bilinearPolynomial ≤ 9 ∧
    totalComplexity (Tensor.ofSigns (pathSquareZeroSigns 3 2 ![0, 2] ![1, 1]) :
      Tensor _ _ _ ℂ).bilinearPolynomial ≤ 9 :=
  ⟨totalComplexity_ofSigns_le _ (by decide) _ (by decide),
    totalComplexity_ofSigns_le _ (by decide) _ (by decide)⟩

end RadicalSquareZeroPathAlgebras.R004867
