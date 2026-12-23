import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a straight-line program multiplies a `2 × 5` matrix by a `5 ×
11` matrix with at most `198` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R001577

open OpenTanuki StraightLine

/-- Over the field with two elements, the total complexity of `⟨2, 5, 11⟩` is at most `198`. -/
theorem main :
    totalComplexity (Tensor.matMul 2 5 11 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 198 :=
  totalComplexity_matMul_le (ZMod 2) 2 5 11 198 (by norm_num) (by norm_num)

end MatrixAlgebras.R001577
