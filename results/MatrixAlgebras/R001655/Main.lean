import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a quadratic algorithm multiplies a `2 × 6` matrix by a `6 ×
12` matrix with at most `111` products of linear forms. Waksman's commutative algorithm uses `111`.
-/

namespace MatrixAlgebras.R001655

open OpenTanuki StraightLine

/-- Over the field with three elements, the quadratic complexity of `⟨2, 6, 12⟩` is at most `111`.
-/
theorem main :
    quadraticComplexity (Tensor.matMul 2 6 12 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤
      111 := by
  let _ : Invertible (2 : (ZMod 3)) := ⟨2, by decide, by decide⟩
  exact quadraticComplexity_matMul_waksman_le (ZMod 3) 2 6 12 111 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R001655
