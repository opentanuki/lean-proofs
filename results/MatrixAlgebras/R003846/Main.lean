import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Algebra.CharP.Basic

/-! Over every field of characteristic other than two, a quadratic algorithm multiplies a `10 × 10`
matrix by a `10 × 10` matrix with at most `595` products of linear forms. Waksman's commutative
algorithm uses `595`. -/

namespace MatrixAlgebras.R003846

open OpenTanuki StraightLine

/-- Over every field of characteristic other than two, the quadratic complexity of `⟨10, 10, 10⟩` is
at most `595`. -/
theorem main (F : Type*) [Field F] (hF : ringChar F ≠ 2) :
    quadraticComplexity (Tensor.matMul 10 10 10 : Tensor _ _ _ F).bilinearPolynomial ≤ 595 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hF)
  exact quadraticComplexity_matMul_waksman_le F 10 10 10 595 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R003846
