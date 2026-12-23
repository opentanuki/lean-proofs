import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a straight-line program multiplies a `2 × 4` matrix by a `4 ×
5` matrix with at most `70` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R001469

open OpenTanuki StraightLine

/-- Over the field with two elements, the total complexity of `⟨2, 4, 5⟩` is at most `70`. -/
theorem main :
    totalComplexity (Tensor.matMul 2 4 5 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 70 :=
  totalComplexity_matMul_le (ZMod 2) 2 4 5 70 (by norm_num) (by norm_num)

end MatrixAlgebras.R001469
