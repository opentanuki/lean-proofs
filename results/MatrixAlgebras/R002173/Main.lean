import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a quadratic algorithm multiplies a `3 × 4` matrix by a `4 × 6`
matrix with at most `54` products of linear forms. Winograd's commutative algorithm uses `54`. -/

namespace MatrixAlgebras.R002173

open OpenTanuki StraightLine

/-- Over the field with two elements, the quadratic complexity of `⟨3, 4, 6⟩` is at most `54`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 3 4 6 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 54 :=
  quadraticComplexity_matMul_winograd_le (ZMod 2) 3 4 6 54 (by norm_num) (by norm_num)

end MatrixAlgebras.R002173
