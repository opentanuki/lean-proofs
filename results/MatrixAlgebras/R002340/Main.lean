import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a `4 × 4` matrix by a `4
× 6` matrix with at most `168` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R002340

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of `⟨4, 4, 6⟩` is at most `168`. -/
theorem main :
    totalComplexity (Tensor.matMul 4 4 6 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 168 :=
  totalComplexity_matMul_le (ZMod 3) 4 4 6 168 (by norm_num) (by norm_num)

end MatrixAlgebras.R002340
