import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `2 × 3` matrix by a `3 ×
3` matrix with at most `15` products of linear forms. Rosowski's commutative algorithm uses `15`. -/

namespace MatrixAlgebras.R001253

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨2, 3, 3⟩` is at most `15`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 3 3 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 15 :=
  quadraticComplexity_matMul_rosowski_odd_le (ZMod 3) 2 3 3 15 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001253
