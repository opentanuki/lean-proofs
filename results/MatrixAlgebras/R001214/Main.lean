import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `2 × 3` matrix by a `3 ×
16` matrix with at most `74` products of linear forms. Rosowski's commutative algorithm uses `74`.
-/

namespace MatrixAlgebras.R001214

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨2, 3, 16⟩` is at most `74`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 3 16 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 74 :=
  quadraticComplexity_matMul_rosowski_odd_even_le (ZMod 3) 2 3 16 74 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001214
