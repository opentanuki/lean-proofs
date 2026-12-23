import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Algebra.CharP.Basic

/-! Over every field of characteristic other than two, a quadratic algorithm multiplies a `14 × 14`
matrix by a `14 × 14` matrix with at most `1561` products of linear forms. Waksman's commutative
algorithm uses `1561`. -/

namespace MatrixAlgebras.R003905

open OpenTanuki StraightLine

/-- Over every field of characteristic other than two, the quadratic complexity of `⟨14, 14, 14⟩` is
at most `1561`. -/
theorem main (F : Type*) [Field F] (hF : ringChar F ≠ 2) :
    quadraticComplexity (Tensor.matMul 14 14 14 : Tensor _ _ _ F).bilinearPolynomial ≤ 1561 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hF)
  exact quadraticComplexity_matMul_waksman_le F 14 14 14 1561 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R003905
