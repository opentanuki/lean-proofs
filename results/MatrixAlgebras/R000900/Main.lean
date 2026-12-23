import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a quadratic algorithm multiplies a `2 × 2` matrix by a `2 × 4`
matrix with at most `14` products of linear forms. Winograd's commutative algorithm uses `14`. -/

namespace MatrixAlgebras.R000900

open OpenTanuki StraightLine

/-- Over the field with two elements, the quadratic complexity of `⟨2, 2, 4⟩` is at most `14`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 2 4 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 14 :=
  quadraticComplexity_matMul_winograd_le (ZMod 2) 2 2 4 14 (by norm_num) (by norm_num)

end MatrixAlgebras.R000900
