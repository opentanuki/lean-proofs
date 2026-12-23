import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `2 × 4` matrix by a `4 ×
7` matrix with at most `44` products of linear forms. Waksman's commutative algorithm uses `44`. -/

namespace MatrixAlgebras.R001528

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨2, 4, 7⟩` is at most `44`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 4 7 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 44 := by
  let _ : Invertible (2 : (ZMod 3)) := ⟨2, by decide, by decide⟩
  exact quadraticComplexity_matMul_waksman_le (ZMod 3) 2 4 7 44 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R001528
