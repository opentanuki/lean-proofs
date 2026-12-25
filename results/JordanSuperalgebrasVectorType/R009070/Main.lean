import OpenTanuki.Algebra.NaiveBounds
import Catalogue.JordanSuperalgebrasVectorType

/-! Over every field `F`, multiplication in the Jordan superalgebra of vector type
`J(Z, δ) = Z ⊕ Z x` over `Z = F[t]/(t^p)` has tensor rank at most `(2 p)²`: expanding both factors in the
basis `t^k, t^k x` of size `2 p` writes the product with one multiplication for each pair of basis elements. -/

namespace JordanSuperalgebrasVectorType.R009070

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `J(Z, δ)` with `Z = F[t]/(t^p)` has tensor
rank at most `(2 p)²`. -/
theorem main (p : ℕ) (F : Type*) [Field F] :
    bilinearRank (vectorTypeJordanSuperalgebraMultiplication p F) ≤ (2 * p) ^ 2 := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := JordanSuperalgebrasVectorType p F)
  rw [finrank_eq_of_basis (JordanSuperalgebrasVectorType.basis p F), ← pow_two] at h
  exact h

end JordanSuperalgebrasVectorType.R009070
