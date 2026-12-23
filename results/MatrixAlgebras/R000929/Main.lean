import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `2 × 2` matrix by a `2 ×
5` matrix with at most `16` products of linear forms. Waksman's commutative algorithm uses `16`. -/

namespace MatrixAlgebras.R000929

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨2, 2, 5⟩` is at most `16`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 2 5 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 16 := by
  let _ : Invertible (2 : (ZMod 3)) := ⟨2, by decide, by decide⟩
  exact quadraticComplexity_matMul_waksman_le (ZMod 3) 2 2 5 16 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R000929
