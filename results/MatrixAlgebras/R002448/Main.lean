import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a quadratic algorithm multiplies a `5 × 6` matrix by a `6 × 6`
matrix with at most `123` products of linear forms. Winograd's commutative algorithm uses `123`. -/

namespace MatrixAlgebras.R002448

open OpenTanuki StraightLine

/-- Over the field with two elements, the quadratic complexity of `⟨5, 6, 6⟩` is at most `123`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 5 6 6 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 123 :=
  quadraticComplexity_matMul_winograd_le (ZMod 2) 5 6 6 123 (by norm_num) (by norm_num)

end MatrixAlgebras.R002448
