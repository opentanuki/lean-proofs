import OpenTanuki.Algebra.NaiveBounds
import Catalogue.BinaryExtensionFields

/-! Over the field `K` with two elements, carry-less multiplication of two words of `w`
bits has tensor rank at most `w²`: the schoolbook method computes one product `u_i v_j` for each
pair of input bits. -/

namespace BinaryExtensionFields.R009009

open OpenTanuki Catalogue Module

/-- Over the field with two elements, carry-less multiplication of two words of `w`
bits has tensor rank at most `w²`. -/
theorem main (w : ℕ) : bilinearRank (carryLessMultiplication w) ≤ w ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (carryLessMultiplication w)
  rw [Module.finrank_fin_fun, ← pow_two] at h
  exact h

end BinaryExtensionFields.R009009
