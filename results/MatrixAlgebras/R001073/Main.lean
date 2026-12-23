import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `2 × 3` matrix by a `3 ×
10` matrix with at most `47` products of linear forms. Rosowski's commutative algorithm uses `47`.
-/

namespace MatrixAlgebras.R001073

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨2, 3, 10⟩` is at most `47`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 3 10 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 47 :=
  quadraticComplexity_matMul_rosowski_odd_even_le (ZMod 3) 2 3 10 47 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001073
