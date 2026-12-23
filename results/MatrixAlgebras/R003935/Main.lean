import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Algebra.CharP.Basic

/-! Over every field of characteristic other than two, a quadratic algorithm multiplies a `16 × 16`
matrix by a `16 × 16` matrix with at most `2296` products of linear forms. Waksman's commutative
algorithm uses `2296`. -/

namespace MatrixAlgebras.R003935

open OpenTanuki StraightLine

/-- Over every field of characteristic other than two, the quadratic complexity of `⟨16, 16, 16⟩` is
at most `2296`. -/
theorem main (F : Type*) [Field F] (hF : ringChar F ≠ 2) :
    quadraticComplexity (Tensor.matMul 16 16 16 : Tensor _ _ _ F).bilinearPolynomial ≤ 2296 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hF)
  exact quadraticComplexity_matMul_waksman_le F 16 16 16 2296 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R003935
