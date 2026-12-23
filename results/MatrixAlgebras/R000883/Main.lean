import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a `2 × 2` matrix by a `2
× 3` matrix with at most `18` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R000883

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of `⟨2, 2, 3⟩` is at most `18`. -/
theorem main :
    totalComplexity (Tensor.matMul 2 2 3 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 18 :=
  totalComplexity_matMul_le (ZMod 3) 2 2 3 18 (by norm_num) (by norm_num)

end MatrixAlgebras.R000883
