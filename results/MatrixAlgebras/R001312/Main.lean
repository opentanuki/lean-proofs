import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `2 × 3` matrix by a `3 ×
6` matrix with at most `29` products of linear forms. Rosowski's commutative algorithm uses `29`. -/

namespace MatrixAlgebras.R001312

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨2, 3, 6⟩` is at most `29`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 3 6 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 29 :=
  quadraticComplexity_matMul_rosowski_odd_even_le (ZMod 3) 2 3 6 29 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001312
