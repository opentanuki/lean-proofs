import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a quadratic algorithm multiplies a `3 × 3` matrix by a `3 × 6`
matrix with at most `40` products of linear forms. Rosowski's commutative algorithm uses `40`. -/

namespace MatrixAlgebras.R002089

open OpenTanuki StraightLine

/-- Over the field with two elements, the quadratic complexity of `⟨3, 3, 6⟩` is at most `40`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 3 3 6 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 40 :=
  quadraticComplexity_matMul_rosowski_odd_even_le (ZMod 2) 3 3 6 40 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R002089
