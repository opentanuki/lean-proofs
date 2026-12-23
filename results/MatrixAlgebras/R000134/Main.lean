import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a straight-line program multiplies a `2 × 3` matrix by a `3 × 3`
matrix with at most `30` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R000134

open OpenTanuki StraightLine

/-- Over the complex numbers, the total complexity of `⟨2, 3, 3⟩` is at most `30`. -/
theorem main :
    totalComplexity (Tensor.matMul 2 3 3 : Tensor _ _ _ ℂ).bilinearPolynomial ≤ 30 :=
  totalComplexity_matMul_le ℂ 2 3 3 30 (by norm_num) (by norm_num)

end MatrixAlgebras.R000134
