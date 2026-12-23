import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `3 × 5` matrix by a `5 ×
6` matrix with at most `66` products of linear forms. Rosowski's commutative algorithm uses `66`. -/

namespace MatrixAlgebras.R002256

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨3, 5, 6⟩` is at most `66`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 3 5 6 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 66 :=
  quadraticComplexity_matMul_rosowski_odd_even_le (ZMod 3) 3 5 6 66 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R002256
