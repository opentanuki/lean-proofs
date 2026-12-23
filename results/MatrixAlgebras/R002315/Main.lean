import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a `4 × 4` matrix by a `4
× 5` matrix with at most `140` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R002315

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of `⟨4, 4, 5⟩` is at most `140`. -/
theorem main :
    totalComplexity (Tensor.matMul 4 4 5 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 140 :=
  totalComplexity_matMul_le (ZMod 3) 4 4 5 140 (by norm_num) (by norm_num)

end MatrixAlgebras.R002315
