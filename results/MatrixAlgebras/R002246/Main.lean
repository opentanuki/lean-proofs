import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a straight-line program multiplies a `3 × 5` matrix by a `5 ×
6` matrix with at most `162` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R002246

open OpenTanuki StraightLine

/-- Over the field with two elements, the total complexity of `⟨3, 5, 6⟩` is at most `162`. -/
theorem main :
    totalComplexity (Tensor.matMul 3 5 6 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 162 :=
  totalComplexity_matMul_le (ZMod 2) 3 5 6 162 (by norm_num) (by norm_num)

end MatrixAlgebras.R002246
