import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `2 × 3` matrix by a `3 ×
11` matrix with at most `51` products of linear forms. Rosowski's commutative algorithm uses `51`.
-/

namespace MatrixAlgebras.R001098

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨2, 3, 11⟩` is at most `51`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 3 11 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 51 :=
  quadraticComplexity_matMul_rosowski_odd_le (ZMod 3) 2 3 11 51 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001098
