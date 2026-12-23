import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `2 × 2` matrix by a `2 ×
4` matrix with at most `13` products of linear forms. Waksman's commutative algorithm uses `13`. -/

namespace MatrixAlgebras.R000907

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨2, 2, 4⟩` is at most `13`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 2 4 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 13 := by
  let _ : Invertible (2 : (ZMod 3)) := ⟨2, by decide, by decide⟩
  exact quadraticComplexity_matMul_waksman_le (ZMod 3) 2 2 4 13 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R000907
