import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a quadratic algorithm multiplies a `4 × 6` matrix by a `6 × 6`
matrix with at most `102` products of linear forms. Winograd's commutative algorithm uses `102`. -/

namespace MatrixAlgebras.R002384

open OpenTanuki StraightLine

/-- Over the field with two elements, the quadratic complexity of `⟨4, 6, 6⟩` is at most `102`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 4 6 6 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 102 :=
  quadraticComplexity_matMul_winograd_le (ZMod 2) 4 6 6 102 (by norm_num) (by norm_num)

end MatrixAlgebras.R002384
