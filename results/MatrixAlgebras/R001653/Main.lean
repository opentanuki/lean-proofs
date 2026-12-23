import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a `2 × 6` matrix by a `6
× 12` matrix with at most `264` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R001653

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of `⟨2, 6, 12⟩` is at most `264`. -/
theorem main :
    totalComplexity (Tensor.matMul 2 6 12 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 264 :=
  totalComplexity_matMul_le (ZMod 3) 2 6 12 264 (by norm_num) (by norm_num)

end MatrixAlgebras.R001653
