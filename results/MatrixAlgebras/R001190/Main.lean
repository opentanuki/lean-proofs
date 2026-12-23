import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a `2 × 3` matrix by a `3
× 15` matrix with at most `150` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R001190

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of `⟨2, 3, 15⟩` is at most `150`. -/
theorem main :
    totalComplexity (Tensor.matMul 2 3 15 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 150 :=
  totalComplexity_matMul_le (ZMod 3) 2 3 15 150 (by norm_num) (by norm_num)

end MatrixAlgebras.R001190
