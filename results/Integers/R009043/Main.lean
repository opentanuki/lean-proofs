import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Integers

/-! Over the integers, integer multiplication `(a, b) ↦ a b` has tensor rank at most `1`:
the integers have the basis `1`, and the product is the single multiplication of the two
coordinates. -/

namespace Integers.R009043

open OpenTanuki Catalogue Module

/-- Over the integers, integer multiplication has tensor rank at most `1 · 1 = 1`. -/
theorem main : bilinearRank integerMultiplication ≤ 1 := by
  have h := algebraRank_le_finrank_mul_finrank (R := ℤ) (A := Integers)
  rw [finrank_eq_of_basis Integers.basis] at h
  exact h

end Integers.R009043
