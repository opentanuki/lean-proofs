import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a `2 × 3` matrix by a `3
× 3` matrix with at most `30` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R001251

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of `⟨2, 3, 3⟩` is at most `30`. -/
theorem main :
    totalComplexity (Tensor.matMul 2 3 3 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 30 :=
  totalComplexity_matMul_le (ZMod 3) 2 3 3 30 (by norm_num) (by norm_num)

end MatrixAlgebras.R001251
