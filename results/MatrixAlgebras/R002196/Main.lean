import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a straight-line program multiplies a `3 × 4` matrix by a `4 ×
7` matrix with at most `147` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R002196

open OpenTanuki StraightLine

/-- Over the field with two elements, the total complexity of `⟨3, 4, 7⟩` is at most `147`. -/
theorem main :
    totalComplexity (Tensor.matMul 3 4 7 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 147 :=
  totalComplexity_matMul_le (ZMod 2) 3 4 7 147 (by norm_num) (by norm_num)

end MatrixAlgebras.R002196
