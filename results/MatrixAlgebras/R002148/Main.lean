import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a quadratic algorithm multiplies a `3 × 4` matrix by a `4 × 5`
matrix with at most `46` products of linear forms. Winograd's commutative algorithm uses `46`. -/

namespace MatrixAlgebras.R002148

open OpenTanuki StraightLine

/-- Over the field with two elements, the quadratic complexity of `⟨3, 4, 5⟩` is at most `46`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 3 4 5 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 46 :=
  quadraticComplexity_matMul_winograd_le (ZMod 2) 3 4 5 46 (by norm_num) (by norm_num)

end MatrixAlgebras.R002148
