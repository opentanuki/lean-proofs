import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `2 × 2` matrix by a `2 ×
7` matrix with at most `22` products of linear forms. Waksman's commutative algorithm uses `22`. -/

namespace MatrixAlgebras.R000973

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨2, 2, 7⟩` is at most `22`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 2 7 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 22 := by
  let _ : Invertible (2 : (ZMod 3)) := ⟨2, by decide, by decide⟩
  exact quadraticComplexity_matMul_waksman_le (ZMod 3) 2 2 7 22 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R000973
