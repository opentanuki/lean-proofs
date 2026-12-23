import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `4 × 4` matrix by a `4 ×
5` matrix with at most `56` products of linear forms. Waksman's commutative algorithm uses `56`. -/

namespace MatrixAlgebras.R002317

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨4, 4, 5⟩` is at most `56`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 4 4 5 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 56 := by
  let _ : Invertible (2 : (ZMod 3)) := ⟨2, by decide, by decide⟩
  exact quadraticComplexity_matMul_waksman_le (ZMod 3) 4 4 5 56 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R002317
