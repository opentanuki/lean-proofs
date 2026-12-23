import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a quadratic algorithm multiplies a `2 × 4` matrix by a `4 × 8`
matrix with at most `52` products of linear forms. Winograd's commutative algorithm uses `52`. -/

namespace MatrixAlgebras.R001545

open OpenTanuki StraightLine

/-- Over the field with two elements, the quadratic complexity of `⟨2, 4, 8⟩` is at most `52`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 4 8 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 52 :=
  quadraticComplexity_matMul_winograd_le (ZMod 2) 2 4 8 52 (by norm_num) (by norm_num)

end MatrixAlgebras.R001545
