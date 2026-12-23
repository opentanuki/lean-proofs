import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `3 × 5` matrix by a `5 ×
5` matrix with at most `55` products of linear forms. Rosowski's commutative algorithm uses `55`. -/

namespace MatrixAlgebras.R002231

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨3, 5, 5⟩` is at most `55`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 3 5 5 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 55 :=
  quadraticComplexity_matMul_rosowski_odd_le (ZMod 3) 3 5 5 55 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R002231
