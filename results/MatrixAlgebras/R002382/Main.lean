import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a straight-line program multiplies a `4 × 6` matrix by a `6 ×
6` matrix with at most `264` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R002382

open OpenTanuki StraightLine

/-- Over the field with two elements, the total complexity of `⟨4, 6, 6⟩` is at most `264`. -/
theorem main :
    totalComplexity (Tensor.matMul 4 6 6 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 264 :=
  totalComplexity_matMul_le (ZMod 2) 4 6 6 264 (by norm_num) (by norm_num)

end MatrixAlgebras.R002382
