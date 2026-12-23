import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `2 × 9` matrix by a `9 ×
11` matrix with at most `153` products of linear forms. Rosowski's commutative algorithm uses `153`.
-/

namespace MatrixAlgebras.R001859

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨2, 9, 11⟩` is at most `153`.
-/
theorem main :
    quadraticComplexity (Tensor.matMul 2 9 11 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 153 :=
  quadraticComplexity_matMul_rosowski_odd_le (ZMod 3) 2 9 11 153 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001859
