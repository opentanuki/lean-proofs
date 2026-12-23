import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `2 × 5` matrix by a `5 ×
11` matrix with at most `85` products of linear forms. Rosowski's commutative algorithm uses `85`.
-/

namespace MatrixAlgebras.R001587

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨2, 5, 11⟩` is at most `85`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 5 11 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 85 :=
  quadraticComplexity_matMul_rosowski_odd_le (ZMod 3) 2 5 11 85 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001587
