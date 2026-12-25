import Catalogue.RankHelpers.ResidueFieldTransfer
import Catalogue.NtruConvolutionRings

/-! For every `q ≥ 2` and `n ≥ 1`, multiplication in the NTRU ring `R[x]/(x^n - 1)` over
`R = ℤ/q` has tensor rank at least `n`. The ring is unital with the basis `1, x, …, x^(n - 1)`;
`ℤ/q` is a field only for prime `q`, and in general the bound follows by reducing the coefficients
modulo a maximal ideal, which does not raise the rank. -/

namespace NtruConvolutionRings.R009054

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- For every `q ≥ 2` and `n ≥ 1`, multiplication in `(ℤ/q)[x]/(x^n - 1)` has tensor rank
at least `n` over `ℤ/q`. -/
theorem main (n q : ℕ) [NeZero n] [Fact (1 < q)] :
    haveI := Module.Free.of_basis (NtruConvolutionRings.basis n q)
    haveI := Module.Finite.of_basis (NtruConvolutionRings.basis n q)
    n ≤ bilinearRank (ntruRingMultiplication n q) := by
  have := Module.Free.of_basis (NtruConvolutionRings.basis n q)
  have := Module.Finite.of_basis (NtruConvolutionRings.basis n q)
  exact le_algebraRank_of_left_unit (NtruConvolutionRings.basis n q) 1 one_mul

end NtruConvolutionRings.R009054
