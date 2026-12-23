import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a `5 × 6` matrix by a `6
× 6` matrix with at most `330` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R002454

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of `⟨5, 6, 6⟩` is at most `330`. -/
theorem main :
    totalComplexity (Tensor.matMul 5 6 6 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 330 :=
  totalComplexity_matMul_le (ZMod 3) 5 6 6 330 (by norm_num) (by norm_num)

end MatrixAlgebras.R002454
