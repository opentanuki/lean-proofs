import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a `2 × 5` matrix by a `5
× 9` matrix with at most `162` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R001628

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of `⟨2, 5, 9⟩` is at most `162`. -/
theorem main :
    totalComplexity (Tensor.matMul 2 5 9 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 162 :=
  totalComplexity_matMul_le (ZMod 3) 2 5 9 162 (by norm_num) (by norm_num)

end MatrixAlgebras.R001628
