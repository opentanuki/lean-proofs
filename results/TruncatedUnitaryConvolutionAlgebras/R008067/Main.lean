import OpenTanuki.Algebra.NaiveBounds
import Catalogue.TruncatedUnitaryConvolutionAlgebras

/-! Over every commutative ring `R` with the strong rank condition, multiplication in the truncated
unitary convolution algebra `D*_n(R)` has tensor rank at most `n²`: one product for each pair of
basis elements of the algebra, which has dimension `n`. -/

namespace TruncatedUnitaryConvolutionAlgebras.R008067

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, multiplication in the truncated
unitary convolution algebra `D*_n(R)` has tensor rank at most `n²`. -/
theorem main (n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (truncatedUnitaryConvolution n R) ≤ n * n := by
  have h := algebraRank_le_finrank_mul_finrank
    (R := R) (A := TruncatedUnitaryConvolutionAlgebras n R)
  rw [finrank_eq_of_basis (Catalogue.TruncatedUnitaryConvolutionAlgebras.basis n R)] at h
  exact h

end TruncatedUnitaryConvolutionAlgebras.R008067
