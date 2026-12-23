import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a `2 × 3` matrix by a `3
× 16` matrix with at most `160` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R001212

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of `⟨2, 3, 16⟩` is at most `160`. -/
theorem main :
    totalComplexity (Tensor.matMul 2 3 16 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 160 :=
  totalComplexity_matMul_le (ZMod 3) 2 3 16 160 (by norm_num) (by norm_num)

end MatrixAlgebras.R001212
