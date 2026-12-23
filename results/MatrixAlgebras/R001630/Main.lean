import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `2 × 5` matrix by a `5 ×
9` matrix with at most `70` products of linear forms. Rosowski's commutative algorithm uses `70`. -/

namespace MatrixAlgebras.R001630

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨2, 5, 9⟩` is at most `70`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 5 9 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 70 :=
  quadraticComplexity_matMul_rosowski_odd_le (ZMod 3) 2 5 9 70 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001630
