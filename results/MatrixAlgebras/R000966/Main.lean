import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a quadratic algorithm multiplies a `2 × 2` matrix by a `2 × 7`
matrix with at most `23` products of linear forms. Winograd's commutative algorithm uses `23`. -/

namespace MatrixAlgebras.R000966

open OpenTanuki StraightLine

/-- Over the field with two elements, the quadratic complexity of `⟨2, 2, 7⟩` is at most `23`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 2 7 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 23 :=
  quadraticComplexity_matMul_winograd_le (ZMod 2) 2 2 7 23 (by norm_num) (by norm_num)

end MatrixAlgebras.R000966
