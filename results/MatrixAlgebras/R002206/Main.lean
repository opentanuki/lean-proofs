import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `3 × 4` matrix by a `4 ×
7` matrix with at most `60` products of linear forms. Waksman's commutative algorithm uses `60`. -/

namespace MatrixAlgebras.R002206

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨3, 4, 7⟩` is at most `60`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 3 4 7 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 60 := by
  let _ : Invertible (2 : (ZMod 3)) := ⟨2, by decide, by decide⟩
  exact quadraticComplexity_matMul_waksman_le (ZMod 3) 3 4 7 60 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R002206
