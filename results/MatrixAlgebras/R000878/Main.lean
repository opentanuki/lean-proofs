import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a quadratic algorithm multiplies a `2 × 2` matrix by a `2 × 3`
matrix with at most `11` products of linear forms. Winograd's commutative algorithm uses `11`. -/

namespace MatrixAlgebras.R000878

open OpenTanuki StraightLine

/-- Over the field with two elements, the quadratic complexity of `⟨2, 2, 3⟩` is at most `11`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 2 3 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial ≤ 11 :=
  quadraticComplexity_matMul_winograd_le (ZMod 2) 2 2 3 11 (by norm_num) (by norm_num)

end MatrixAlgebras.R000878
