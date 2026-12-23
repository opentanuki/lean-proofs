import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `2 × 4` matrix by a `4 ×
5` matrix with at most `32` products of linear forms. Waksman's commutative algorithm uses `32`. -/

namespace MatrixAlgebras.R001478

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨2, 4, 5⟩` is at most `32`. -/
theorem main :
    quadraticComplexity (Tensor.matMul 2 4 5 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 32 := by
  let _ : Invertible (2 : (ZMod 3)) := ⟨2, by decide, by decide⟩
  exact quadraticComplexity_matMul_waksman_le (ZMod 3) 2 4 5 32 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R001478
