import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `2 × 2` matrix by a `2 ×
6` matrix with at most `19` products of linear forms. Waksman's commutative algorithm uses `19`. -/

namespace MatrixAlgebras.R000951

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨2, 2, 6⟩` is at most `19`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 2 6 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 19 := by
  let _ : Invertible (2 : (ZMod 3)) := ⟨2, by decide, by decide⟩
  exact quadraticComplexity_matMul_waksman_le (ZMod 3) 2 2 6 19 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R000951
