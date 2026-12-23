import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `3 × 4` matrix by a `4 ×
4` matrix with at most `36` products of linear forms. Waksman's commutative algorithm uses `36`. -/

namespace MatrixAlgebras.R002131

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨3, 4, 4⟩` is at most `36`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 3 4 4 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 36 := by
  let _ : Invertible (2 : (ZMod 3)) := ⟨2, by decide, by decide⟩
  exact quadraticComplexity_matMul_waksman_le (ZMod 3) 3 4 4 36 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R002131
