import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.JordanSuperalgebrasVectorType

/-! Over every field `F`, multiplication in the Jordan superalgebra of vector type
`J(Z, δ) = Z ⊕ Z x` over `Z = F[t]/(t^p)` has tensor rank at least its dimension `2 p`. The
superalgebra has the identity `1 ∈ Z`, so the products with it give every element, and the values
of the product span the whole algebra; no associativity is used. -/

namespace JordanSuperalgebrasVectorType.R009069

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `J(Z, δ)` with `Z = F[t]/(t^p)`, of dimension
`2 p`, has tensor rank at least `2 p`. -/
theorem main (p : ℕ) (F : Type*) [Field F] :
    2 * p ≤ bilinearRank (vectorTypeJordanSuperalgebraMultiplication p F) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have h := finrank_le_algebraRank_of_isUnital (F := F)
      (JordanSuperalgebrasVectorType.isUnital hp F)
    rw [finrank_eq_of_basis (JordanSuperalgebrasVectorType.basis p F)] at h
    exact h

end JordanSuperalgebrasVectorType.R009069
