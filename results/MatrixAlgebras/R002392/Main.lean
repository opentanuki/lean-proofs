import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `4 × 6` matrix by a `6 ×
6` matrix with at most `99` products of linear forms. Waksman's commutative algorithm uses `99`. -/

namespace MatrixAlgebras.R002392

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨4, 6, 6⟩` is at most `99`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 4 6 6 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 99 := by
  let _ : Invertible (2 : (ZMod 3)) := ⟨2, by decide, by decide⟩
  exact quadraticComplexity_matMul_waksman_le (ZMod 3) 4 6 6 99 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R002392
