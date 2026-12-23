import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Algebra.CharP.Basic

/-! Over every field of characteristic other than two, a quadratic algorithm multiplies a `12 × 12`
matrix by a `12 × 12` matrix with at most `1002` products of linear forms. Waksman's commutative
algorithm uses `1002`. -/

namespace MatrixAlgebras.R003876

open OpenTanuki StraightLine

/-- Over every field of characteristic other than two, the quadratic complexity of `⟨12, 12, 12⟩` is
at most `1002`. -/
theorem main (F : Type*) [Field F] (hF : ringChar F ≠ 2) :
    quadraticComplexity (Tensor.matMul 12 12 12 : Tensor _ _ _ F).bilinearPolynomial ≤ 1002 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hF)
  exact quadraticComplexity_matMul_waksman_le F 12 12 12 1002 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R003876
