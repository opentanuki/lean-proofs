import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a `3 × 3` matrix by a `3
× 6` matrix with at most `90` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R002095

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of `⟨3, 3, 6⟩` is at most `90`. -/
theorem main :
    totalComplexity (Tensor.matMul 3 3 6 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 90 :=
  totalComplexity_matMul_le (ZMod 3) 3 3 6 90 (by norm_num) (by norm_num)

end MatrixAlgebras.R002095
