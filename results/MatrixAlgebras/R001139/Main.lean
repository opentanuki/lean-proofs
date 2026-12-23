import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a quadratic algorithm multiplies a `2 × 3` matrix by a `3 ×
13` matrix with at most `60` products of linear forms. Rosowski's commutative algorithm uses `60`.
-/

namespace MatrixAlgebras.R001139

open OpenTanuki StraightLine

/-- Over the field with two elements, the quadratic complexity of `⟨2, 3, 13⟩` is at most `60`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 3 13 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 60 :=
  quadraticComplexity_matMul_rosowski_odd_le (ZMod 2) 2 3 13 60 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001139
