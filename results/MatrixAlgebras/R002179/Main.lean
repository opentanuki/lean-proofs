import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a `3 × 4` matrix by a `4
× 6` matrix with at most `126` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R002179

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of `⟨3, 4, 6⟩` is at most `126`. -/
theorem main :
    totalComplexity (Tensor.matMul 3 4 6 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 126 :=
  totalComplexity_matMul_le (ZMod 3) 3 4 6 126 (by norm_num) (by norm_num)

end MatrixAlgebras.R002179
