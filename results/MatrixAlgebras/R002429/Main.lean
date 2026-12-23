import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a `5 × 5` matrix by a `5
× 6` matrix with at most `270` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R002429

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of `⟨5, 5, 6⟩` is at most `270`. -/
theorem main :
    totalComplexity (Tensor.matMul 5 5 6 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 270 :=
  totalComplexity_matMul_le (ZMod 3) 5 5 6 270 (by norm_num) (by norm_num)

end MatrixAlgebras.R002429
