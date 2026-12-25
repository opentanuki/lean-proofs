import OpenTanuki.Algebra.NaiveBounds
import Catalogue.JordanSuperalgebrasOfSuperforms

/-! Over every field, multiplication in the Jordan superalgebra `J(V, f)` of a nondegenerate
superform on a superspace of dimension `m | 2n` has tensor rank at most the square of the dimension
`1 + m + 2 n` of the algebra: expanding both factors in the basis writes the product with one
multiplication for each pair of basis elements. -/

namespace JordanSuperalgebrasOfSuperforms.R007023

open OpenTanuki Catalogue Module

/-- Over every field, multiplication in the Jordan superalgebra `J(V, f)` of a nondegenerate
superform on a superspace of dimension `m | 2n` has tensor rank at most `(1 + m + 2 * n) ^ 2`: one
product for each pair of basis elements. -/
theorem main (m n : ℕ) (F : Type*) [Field F] :
    bilinearRank (superformJordanSuperalgebraMultiplication m n F) ≤ (1 + m + 2 * n) ^ 2 := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := JordanSuperalgebrasOfSuperforms m n F)
  rw [finrank_eq_of_basis (JordanSuperalgebrasOfSuperforms.basis m n F)] at h
  exact le_of_le_of_eq h (sq _).symm

end JordanSuperalgebrasOfSuperforms.R007023
