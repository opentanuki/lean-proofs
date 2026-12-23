import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a `2 × 4` matrix by a `4
× 7` matrix with at most `98` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R001526

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of `⟨2, 4, 7⟩` is at most `98`. -/
theorem main :
    totalComplexity (Tensor.matMul 2 4 7 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 98 :=
  totalComplexity_matMul_le (ZMod 3) 2 4 7 98 (by norm_num) (by norm_num)

end MatrixAlgebras.R001526
