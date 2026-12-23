import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a quadratic algorithm multiplies a `2 × 2` matrix by a `2 × 5`
matrix with at most `17` products of linear forms. Winograd's commutative algorithm uses `17`. -/

namespace MatrixAlgebras.R000922

open OpenTanuki StraightLine

/-- Over the field with two elements, the quadratic complexity of `⟨2, 2, 5⟩` is at most `17`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 2 5 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 17 :=
  quadraticComplexity_matMul_winograd_le (ZMod 2) 2 2 5 17 (by norm_num) (by norm_num)

end MatrixAlgebras.R000922
