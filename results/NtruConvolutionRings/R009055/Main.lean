import OpenTanuki.Algebra.NaiveBounds
import Catalogue.NtruConvolutionRings

/-! For every `q ≥ 2` and `n ≥ 1`, multiplication in the NTRU ring `R[x]/(x^n - 1)` over
`R = ℤ/q` has tensor rank at most `n²`: expanding both factors in the
basis `1, x, …, x^(n - 1)` writes the product with one multiplication for each pair of basis elements. -/

namespace NtruConvolutionRings.R009055

open OpenTanuki Catalogue Module

/-- For every `q ≥ 2` and `n ≥ 1`, multiplication in `(ℤ/q)[x]/(x^n - 1)` has tensor rank
at most `n²` over `ℤ/q`. -/
theorem main (n q : ℕ) [NeZero n] [Fact (1 < q)] :
    haveI := Module.Free.of_basis (NtruConvolutionRings.basis n q)
    haveI := Module.Finite.of_basis (NtruConvolutionRings.basis n q)
    bilinearRank (ntruRingMultiplication n q) ≤ n ^ 2 := by
  have := Module.Free.of_basis (NtruConvolutionRings.basis n q)
  have := Module.Finite.of_basis (NtruConvolutionRings.basis n q)
  have h := algebraRank_le_finrank_mul_finrank (R := ZMod q) (A := NtruConvolutionRings n q)
  rw [finrank_eq_of_basis (NtruConvolutionRings.basis n q), ← pow_two] at h
  exact h

end NtruConvolutionRings.R009055
