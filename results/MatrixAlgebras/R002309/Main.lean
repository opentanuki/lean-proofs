import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a quadratic algorithm multiplies a `4 × 4` matrix by a `4 × 5`
matrix with at most `58` products of linear forms. Winograd's commutative algorithm uses `58`. -/

namespace MatrixAlgebras.R002309

open OpenTanuki StraightLine

/-- Over the field with two elements, the quadratic complexity of `⟨4, 4, 5⟩` is at most `58`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 4 4 5 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 58 :=
  quadraticComplexity_matMul_winograd_le (ZMod 2) 4 4 5 58 (by norm_num) (by norm_num)

end MatrixAlgebras.R002309
