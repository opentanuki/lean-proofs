import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a quadratic algorithm multiplies a `3 × 3` matrix by a `3 × 3`
matrix with at most `21` products of linear forms. Rosowski's commutative algorithm uses `21`. -/

namespace MatrixAlgebras.R003481

open OpenTanuki StraightLine

/-- Over the field with two elements, the quadratic complexity of `⟨3, 3, 3⟩` is at most `21`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 3 3 3 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 21 :=
  quadraticComplexity_matMul_rosowski_odd_le (ZMod 2) 3 3 3 21 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R003481
