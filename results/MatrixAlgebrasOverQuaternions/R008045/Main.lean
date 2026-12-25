import OpenTanuki.Algebra.NaiveBounds
import Catalogue.MatrixAlgebrasOverQuaternions

/-! Over every commutative ring `R` with the strong rank condition, multiplication in the algebra
`M_n(ℍ_R)` of quaternion matrices has tensor rank at most `16 n⁴`: one product for each pair of
basis elements of the algebra, which has dimension `4 n²`. -/

namespace MatrixAlgebrasOverQuaternions.R008045

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, multiplication in the algebra
`M_n(ℍ_R)` of quaternion matrices has tensor rank at most `16 n⁴`. -/
theorem main (n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (quaternionMatrixMultiplication n R) ≤ (4 * (n * n)) * (4 * (n * n)) := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := MatrixAlgebrasOverQuaternions n R)
  rw [finrank_eq_of_basis (Catalogue.MatrixAlgebrasOverQuaternions.basis n R)] at h
  exact h

end MatrixAlgebrasOverQuaternions.R008045
