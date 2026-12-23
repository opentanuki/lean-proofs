import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a quadratic algorithm multiplies a `4 × 4` matrix by a `4 × 6`
matrix with at most `68` products of linear forms. Winograd's commutative algorithm uses `68`. -/

namespace MatrixAlgebras.R002334

open OpenTanuki StraightLine

/-- Over the field with two elements, the quadratic complexity of `⟨4, 4, 6⟩` is at most `68`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 4 4 6 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 68 :=
  quadraticComplexity_matMul_winograd_le (ZMod 2) 4 4 6 68 (by norm_num) (by norm_num)

end MatrixAlgebras.R002334
