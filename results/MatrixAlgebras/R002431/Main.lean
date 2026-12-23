import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `5 × 5` matrix by a `5 ×
6` matrix with at most `102` products of linear forms. Rosowski's commutative algorithm uses `102`.
-/

namespace MatrixAlgebras.R002431

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨5, 5, 6⟩` is at most `102`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 5 5 6 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 102 :=
  quadraticComplexity_matMul_rosowski_odd_even_le (ZMod 3) 5 5 6 102 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R002431
