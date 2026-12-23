import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a quadratic algorithm multiplies a `2 × 2` matrix by a `2 × 6`
matrix with at most `20` products of linear forms. Winograd's commutative algorithm uses `20`. -/

namespace MatrixAlgebras.R000944

open OpenTanuki StraightLine

/-- Over the field with two elements, the quadratic complexity of `⟨2, 2, 6⟩` is at most `20`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 2 6 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 20 :=
  quadraticComplexity_matMul_winograd_le (ZMod 2) 2 2 6 20 (by norm_num) (by norm_num)

end MatrixAlgebras.R000944
