import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a straight-line program multiplies a `3 × 3` matrix by a `3 ×
3` matrix with at most `45` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R003483

open OpenTanuki StraightLine

/-- Over the field with two elements, the total complexity of `⟨3, 3, 3⟩` is at most `45`. -/
theorem main :
    totalComplexity (Tensor.matMul 3 3 3 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 45 :=
  totalComplexity_matMul_le (ZMod 2) 3 3 3 45 (by norm_num) (by norm_num)

end MatrixAlgebras.R003483
