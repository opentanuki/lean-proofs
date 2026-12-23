import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a quadratic algorithm multiplies a `2 × 2` matrix by a `2 × 8`
matrix with at most `26` products of linear forms. Winograd's commutative algorithm uses `26`. -/

namespace MatrixAlgebras.R000988

open OpenTanuki StraightLine

/-- Over the field with two elements, the quadratic complexity of `⟨2, 2, 8⟩` is at most `26`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 2 8 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 26 :=
  quadraticComplexity_matMul_winograd_le (ZMod 2) 2 2 8 26 (by norm_num) (by norm_num)

end MatrixAlgebras.R000988
