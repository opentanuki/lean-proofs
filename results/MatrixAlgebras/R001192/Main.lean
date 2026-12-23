import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `2 × 3` matrix by a `3 ×
15` matrix with at most `69` products of linear forms. Rosowski's commutative algorithm uses `69`.
-/

namespace MatrixAlgebras.R001192

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨2, 3, 15⟩` is at most `69`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 3 15 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 69 :=
  quadraticComplexity_matMul_rosowski_odd_le (ZMod 3) 2 3 15 69 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001192
