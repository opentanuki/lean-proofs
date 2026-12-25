import OpenTanuki.Algebra.NaiveBounds
import Catalogue.JordanSpinFactors

/-! Over every field, the Jordan product of the spin factor `J(F^m)` has tensor rank at most the
square of the dimension `m + 1` of the algebra: expanding both factors in the basis writes the
product with one multiplication for each pair of basis elements. -/

namespace JordanSpinFactors.R007007

open OpenTanuki Catalogue Module

/-- Over every field, the Jordan product of the spin factor `J(F^m)` has tensor rank at most `(m +
1) ^ 2`: one product for each pair of basis elements. -/
theorem main (m : ℕ) (F : Type*) [Field F] :
    bilinearRank (jordanSpinFactorProduct m F) ≤ (m + 1) ^ 2 := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := JordanSpinFactors m F)
  rw [finrank_eq_of_basis (JordanSpinFactors.basis m F)] at h
  exact le_of_le_of_eq h (sq _).symm

end JordanSpinFactors.R007007
