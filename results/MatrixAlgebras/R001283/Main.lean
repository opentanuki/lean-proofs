import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a quadratic algorithm multiplies a `2 × 3` matrix by a `3 × 5`
matrix with at most `24` products of linear forms. Rosowski's commutative algorithm uses `24`. -/

namespace MatrixAlgebras.R001283

open OpenTanuki StraightLine

/-- Over the field with two elements, the quadratic complexity of `⟨2, 3, 5⟩` is at most `24`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 3 5 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 24 :=
  quadraticComplexity_matMul_rosowski_odd_le (ZMod 2) 2 3 5 24 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001283
