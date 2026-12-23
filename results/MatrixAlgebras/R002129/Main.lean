import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a `3 × 4` matrix by a `4
× 4` matrix with at most `84` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R002129

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of `⟨3, 4, 4⟩` is at most `84`. -/
theorem main :
    totalComplexity (Tensor.matMul 3 4 4 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 84 :=
  totalComplexity_matMul_le (ZMod 3) 3 4 4 84 (by norm_num) (by norm_num)

end MatrixAlgebras.R002129
