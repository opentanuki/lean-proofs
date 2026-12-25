import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.TruncatedUnitaryConvolutionAlgebras

/-! Over every field `F`, multiplication in the truncated unitary convolution algebra `D*_n(F)` has
tensor rank at least `2 n - 1`. The algebra is local of dimension `n`, so it has exactly one maximal
two-sided ideal, and the Alder-Strassen theorem bounds the rank by `2 n - 1` for an associative
algebra of dimension `n` with one maximal two-sided ideal. -/

namespace TruncatedUnitaryConvolutionAlgebras.R008066

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the truncated unitary convolution algebra `D*_n(F)` has
tensor rank at least `2 n - 1`. -/
theorem main (n : ℕ) (F : Type*) [Field F] (hn : 0 < n) :
    2 * n - 1 ≤ bilinearRank (truncatedUnitaryConvolution n F) := by
  have : IsLocalRing (TruncatedUnitaryConvolutionAlgebras n F) := Catalogue.TruncatedUnitaryConvolutionAlgebras.isLocal hn F
  have h := algebraRank_alderStrassen_local F (TruncatedUnitaryConvolutionAlgebras n F)
  rw [finrank_eq_of_basis (Catalogue.TruncatedUnitaryConvolutionAlgebras.basis n F)] at h
  exact h

end TruncatedUnitaryConvolutionAlgebras.R008066
