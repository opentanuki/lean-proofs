import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `2 × 3` matrix by a `3 ×
12` matrix with at most `56` products of linear forms. Rosowski's commutative algorithm uses `56`.
-/

namespace MatrixAlgebras.R001123

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨2, 3, 12⟩` is at most `56`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 3 12 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 56 :=
  quadraticComplexity_matMul_rosowski_odd_even_le (ZMod 3) 2 3 12 56 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001123
