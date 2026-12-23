import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `5 × 6` matrix by a `6 ×
6` matrix with at most `120` products of linear forms. Waksman's commutative algorithm uses `120`.
-/

namespace MatrixAlgebras.R002456

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨5, 6, 6⟩` is at most `120`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 5 6 6 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 120 := by
  let _ : Invertible (2 : (ZMod 3)) := ⟨2, by decide, by decide⟩
  exact quadraticComplexity_matMul_waksman_le (ZMod 3) 5 6 6 120 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R002456
