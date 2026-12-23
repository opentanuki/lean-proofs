import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a straight-line program multiplies a `4 × 4` matrix by a `4 ×
4` matrix with at most `112` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R003546

open OpenTanuki StraightLine

/-- Over the field with two elements, the total complexity of `⟨4, 4, 4⟩` is at most `112`. -/
theorem main :
    totalComplexity (Tensor.matMul 4 4 4 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 112 :=
  totalComplexity_matMul_le (ZMod 2) 4 4 4 112 (by norm_num) (by norm_num)

end MatrixAlgebras.R003546
