import OpenTanuki.Algebra.NaiveBounds
import Catalogue.MulticomplexNumbers

/-! Over every commutative ring `R` with the strong rank condition, which every nonzero
commutative ring has, multiplication in the multicomplex numbers `ℂ_n(R)` has tensor rank at most `(2^n)² = 4^n`: expanding both factors in the
basis `e_S` of size `2^n` writes the product with one multiplication for each pair of basis elements. -/

namespace MulticomplexNumbers.R009053

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, multiplication in
`ℂ_n(R)` has tensor rank at most `4^n`. -/
theorem main (n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (multicomplexMultiplication n R) ≤ 4 ^ n := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := MulticomplexNumbers n R)
  rw [finrank_eq_of_basis (MulticomplexNumbers.basis n R), ← mul_pow] at h
  exact h

end MulticomplexNumbers.R009053
