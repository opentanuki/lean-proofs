import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `8 × 8` matrix by a `8 ×
8` matrix with at most `316` products of linear forms. Waksman's commutative algorithm uses `316`.
-/

namespace MatrixAlgebras.R004011

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨8, 8, 8⟩` is at most `316`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 8 8 8 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 316 := by
  let _ : Invertible (2 : (ZMod 3)) := ⟨2, by decide, by decide⟩
  exact quadraticComplexity_matMul_waksman_le (ZMod 3) 8 8 8 316 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R004011
