import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a straight-line program multiplies a `2 × 3` matrix by a `3 ×
12` matrix with at most `120` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R001113

open OpenTanuki StraightLine

/-- Over the field with two elements, the total complexity of `⟨2, 3, 12⟩` is at most `120`. -/
theorem main :
    totalComplexity (Tensor.matMul 2 3 12 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 120 :=
  totalComplexity_matMul_le (ZMod 2) 2 3 12 120 (by norm_num) (by norm_num)

end MatrixAlgebras.R001113
