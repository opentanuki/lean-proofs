import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a straight-line program multiplies a `2 × 3` matrix by a `3 ×
13` matrix with at most `130` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R001137

open OpenTanuki StraightLine

/-- Over the field with two elements, the total complexity of `⟨2, 3, 13⟩` is at most `130`. -/
theorem main :
    totalComplexity (Tensor.matMul 2 3 13 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 130 :=
  totalComplexity_matMul_le (ZMod 2) 2 3 13 130 (by norm_num) (by norm_num)

end MatrixAlgebras.R001137
