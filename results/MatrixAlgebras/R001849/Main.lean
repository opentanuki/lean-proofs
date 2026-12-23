import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a straight-line program multiplies a `2 × 9` matrix by a `9 ×
11` matrix with at most `374` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R001849

open OpenTanuki StraightLine

/-- Over the field with two elements, the total complexity of `⟨2, 9, 11⟩` is at most `374`. -/
theorem main :
    totalComplexity (Tensor.matMul 2 9 11 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 374 :=
  totalComplexity_matMul_le (ZMod 2) 2 9 11 374 (by norm_num) (by norm_num)

end MatrixAlgebras.R001849
