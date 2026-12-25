import OpenTanuki.Algebra.NaiveBounds
import Catalogue.TruncatedDirichletConvolutionAlgebras

/-! Over every commutative ring `R` with the strong rank condition, multiplication in the truncated
Dirichlet convolution algebra `D_n(R)` has tensor rank at most `n²`: one product for each pair of
basis elements of the algebra, which has dimension `n`. -/

namespace TruncatedDirichletConvolutionAlgebras.R008065

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, multiplication in the truncated
Dirichlet convolution algebra `D_n(R)` has tensor rank at most `n²`. -/
theorem main (n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (truncatedDirichletConvolution n R) ≤ n * n := by
  have h := algebraRank_le_finrank_mul_finrank
    (R := R) (A := TruncatedDirichletConvolutionAlgebras n R)
  rw [finrank_eq_of_basis (Catalogue.TruncatedDirichletConvolutionAlgebras.basis n R)] at h
  exact h

end TruncatedDirichletConvolutionAlgebras.R008065
