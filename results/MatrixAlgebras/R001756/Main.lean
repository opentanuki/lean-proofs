import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a `2 × 7` matrix by a `7
× 8` matrix with at most `208` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R001756

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of `⟨2, 7, 8⟩` is at most `208`. -/
theorem main :
    totalComplexity (Tensor.matMul 2 7 8 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 208 :=
  totalComplexity_matMul_le (ZMod 3) 2 7 8 208 (by norm_num) (by norm_num)

end MatrixAlgebras.R001756
