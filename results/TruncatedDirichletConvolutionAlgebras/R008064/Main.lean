import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.TruncatedDirichletConvolutionAlgebras

/-! Over every field `F`, multiplication in the truncated Dirichlet convolution algebra `D_n(F)` has
tensor rank at least `2 n - 1`. The algebra is local of dimension `n`, so it has exactly one maximal
two-sided ideal, and the Alder-Strassen theorem bounds the rank by `2 n - 1` for an associative
algebra of dimension `n` with one maximal two-sided ideal. -/

namespace TruncatedDirichletConvolutionAlgebras.R008064

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the truncated Dirichlet convolution algebra `D_n(F)` has
tensor rank at least `2 n - 1`. -/
theorem main (n : ℕ) (F : Type*) [Field F] (hn : 0 < n) :
    2 * n - 1 ≤ bilinearRank (truncatedDirichletConvolution n F) := by
  have : IsLocalRing (TruncatedDirichletConvolutionAlgebras n F) := Catalogue.TruncatedDirichletConvolutionAlgebras.isLocal hn F
  have h := algebraRank_alderStrassen_local F (TruncatedDirichletConvolutionAlgebras n F)
  rw [finrank_eq_of_basis (Catalogue.TruncatedDirichletConvolutionAlgebras.basis n F)] at h
  exact h

end TruncatedDirichletConvolutionAlgebras.R008064
