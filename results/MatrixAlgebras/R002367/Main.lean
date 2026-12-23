import OpenTanuki.Catalogue.Rosowski
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `4 × 5` matrix by a `5 ×
5` matrix with at most `70` products of linear forms. Rosowski's commutative algorithm uses `70`. -/

namespace MatrixAlgebras.R002367

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨4, 5, 5⟩` is at most `70`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 4 5 5 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 70 :=
  quadraticComplexity_matMul_rosowski_odd_le (ZMod 3) 4 5 5 70 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R002367
