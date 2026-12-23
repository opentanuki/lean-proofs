import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `2 × 3` matrix by a `3 ×
7` matrix with at most `33` products of linear forms. Rosowski's commutative algorithm uses `33`. -/

namespace MatrixAlgebras.R001334

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨2, 3, 7⟩` is at most `33`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 3 7 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 33 :=
  quadraticComplexity_matMul_rosowski_odd_le (ZMod 3) 2 3 7 33 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001334
