import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a quadratic algorithm multiplies a `3 × 4` matrix by a `4 × 4`
matrix with at most `38` products of linear forms. Winograd's commutative algorithm uses `38`. -/

namespace MatrixAlgebras.R002123

open OpenTanuki StraightLine

/-- Over the field with two elements, the quadratic complexity of `⟨3, 4, 4⟩` is at most `38`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 3 4 4 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 38 :=
  quadraticComplexity_matMul_winograd_le (ZMod 2) 3 4 4 38 (by norm_num) (by norm_num)

end MatrixAlgebras.R002123
