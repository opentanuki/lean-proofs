import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a quadratic algorithm multiplies a `3 × 4` matrix by a `4 × 7`
matrix with at most `62` products of linear forms. Winograd's commutative algorithm uses `62`. -/

namespace MatrixAlgebras.R002198

open OpenTanuki StraightLine

/-- Over the field with two elements, the quadratic complexity of `⟨3, 4, 7⟩` is at most `62`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 3 4 7 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 62 :=
  quadraticComplexity_matMul_winograd_le (ZMod 2) 3 4 7 62 (by norm_num) (by norm_num)

end MatrixAlgebras.R002198
