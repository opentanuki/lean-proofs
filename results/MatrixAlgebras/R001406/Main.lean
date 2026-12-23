import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `2 × 3` matrix by a `3 ×
99` matrix with at most `447` products of linear forms. Rosowski's commutative algorithm uses `447`.
-/

namespace MatrixAlgebras.R001406

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨2, 3, 99⟩` is at most `447`.
-/
theorem main :
    quadraticComplexity (Tensor.matMul 2 3 99 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 447 :=
  quadraticComplexity_matMul_rosowski_odd_le (ZMod 3) 2 3 99 447 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001406
