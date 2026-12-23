import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a straight-line program multiplies a `2 × 3` matrix by a `3 ×
25` matrix with at most `250` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R001229

open OpenTanuki StraightLine

/-- Over the field with two elements, the total complexity of `⟨2, 3, 25⟩` is at most `250`. -/
theorem main :
    totalComplexity (Tensor.matMul 2 3 25 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 250 :=
  totalComplexity_matMul_le (ZMod 2) 2 3 25 250 (by norm_num) (by norm_num)

end MatrixAlgebras.R001229
