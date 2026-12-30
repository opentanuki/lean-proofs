import Catalogue.TruncatedDirichletConvolutionAlgebras
import Catalogue.Properties.TruncatedDirichletConvolutionAlgebras
import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Algebra.NaiveBounds
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, truncated Dirichlet convolution on `{1, …, n}` has tensor rank at least
`2n - 1`: for `n ≥ 1` the algebra is local of dimension `n`, and the Alder-Strassen bound for a
local algebra is `2n - 1`. -/

namespace TruncatedDirichletConvolutionAlgebras.R003749
open OpenTanuki Catalogue Module

theorem main (n : ℕ) :
    (2 * n - 1) ≤ OpenTanuki.bilinearRank (Catalogue.truncatedDirichletConvolution n ℂ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : IsLocalRing (TruncatedDirichletConvolutionAlgebras n ℂ) := Catalogue.TruncatedDirichletConvolutionAlgebras.isLocal hn ℂ
    have h := algebraRank_alderStrassen_local ℂ (TruncatedDirichletConvolutionAlgebras n ℂ)
    rw [finrank_eq_of_basis (Catalogue.TruncatedDirichletConvolutionAlgebras.basis n ℂ)] at h
    exact h

end TruncatedDirichletConvolutionAlgebras.R003749