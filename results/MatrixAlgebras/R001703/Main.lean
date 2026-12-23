import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `2 × 7` matrix by a `7 ×
11` matrix with at most `119` products of linear forms. Rosowski's commutative algorithm uses `119`.
-/

namespace MatrixAlgebras.R001703

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨2, 7, 11⟩` is at most `119`.
-/
theorem main :
    quadraticComplexity (Tensor.matMul 2 7 11 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 119 :=
  quadraticComplexity_matMul_rosowski_odd_le (ZMod 3) 2 7 11 119 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001703
