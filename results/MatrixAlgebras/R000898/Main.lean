import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a straight-line program multiplies a `2 × 2` matrix by a `2 ×
4` matrix with at most `24` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R000898

open OpenTanuki StraightLine

/-- Over the field with two elements, the total complexity of `⟨2, 2, 4⟩` is at most `24`. -/
theorem main :
    totalComplexity (Tensor.matMul 2 2 4 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 24 :=
  totalComplexity_matMul_le (ZMod 2) 2 2 4 24 (by norm_num) (by norm_num)

end MatrixAlgebras.R000898
