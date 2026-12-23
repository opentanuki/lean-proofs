import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a quadratic algorithm multiplies a `3 × 3` matrix by a `3 × 5`
matrix with at most `33` products of linear forms. Rosowski's commutative algorithm uses `33`. -/

namespace MatrixAlgebras.R002064

open OpenTanuki StraightLine

/-- Over the field with two elements, the quadratic complexity of `⟨3, 3, 5⟩` is at most `33`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 3 3 5 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 33 :=
  quadraticComplexity_matMul_rosowski_odd_le (ZMod 2) 3 3 5 33 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R002064
