import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a straight-line program multiplies a `2 × 2` matrix by a `2 ×
6` matrix with at most `36` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R000942

open OpenTanuki StraightLine

/-- Over the field with two elements, the total complexity of `⟨2, 2, 6⟩` is at most `36`. -/
theorem main :
    totalComplexity (Tensor.matMul 2 2 6 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 36 :=
  totalComplexity_matMul_le (ZMod 2) 2 2 6 36 (by norm_num) (by norm_num)

end MatrixAlgebras.R000942
