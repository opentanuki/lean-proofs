import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `2 × 7` matrix by a `7 ×
9` matrix with at most `98` products of linear forms. Rosowski's commutative algorithm uses `98`. -/

namespace MatrixAlgebras.R001783

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨2, 7, 9⟩` is at most `98`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 7 9 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 98 :=
  quadraticComplexity_matMul_rosowski_odd_le (ZMod 3) 2 7 9 98 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001783
