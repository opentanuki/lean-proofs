import Catalogue.TruncatedUnitaryConvolutionAlgebras
import Catalogue.Properties.TruncatedUnitaryConvolutionAlgebras
import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Algebra.NaiveBounds
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, truncated unitary convolution on `{1, …, n}` has tensor rank at least
`2n - 1`: for `n ≥ 1` the algebra is local of dimension `n`, and the Alder-Strassen bound for a
local algebra is `2n - 1`. -/

namespace TruncatedUnitaryConvolutionAlgebras.R003752
open OpenTanuki Catalogue Module

theorem main (n : ℕ) :
    (2 * n - 1) ≤ OpenTanuki.bilinearRank (Catalogue.truncatedUnitaryConvolution n ℂ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : IsLocalRing (TruncatedUnitaryConvolutionAlgebras n ℂ) := Catalogue.TruncatedUnitaryConvolutionAlgebras.isLocal hn ℂ
    have h := algebraRank_alderStrassen_local ℂ (TruncatedUnitaryConvolutionAlgebras n ℂ)
    rw [finrank_eq_of_basis (Catalogue.TruncatedUnitaryConvolutionAlgebras.basis n ℂ)] at h
    exact h

end TruncatedUnitaryConvolutionAlgebras.R003752