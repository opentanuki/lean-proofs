import OpenTanuki.Algebra.NaiveBounds
import Catalogue.TotalDegreeTruncatedPolynomialAlgebras
import Catalogue.RankHelpers.TotalDegreeTruncatedPolynomialAlgebras
/-! Over every commutative ring with the strong rank condition, which every nonzero
commutative ring has, multiplication in `R[x_1, …, x_r]/𝔪^(d+1)`, where `𝔪` is the ideal generated
by `x_1, …, x_r`, has tensor rank at most `binom(r + d, r)²`: expanding both factors in the basis
of the `binom(r + d, r) = (r + d)! / (r! d!)` monomials of total degree at most `d` writes the
product with one multiplication for each pair of monomials. -/

namespace TotalDegreeTruncatedPolynomialAlgebras.R009072

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, multiplication in
`R[x_1, …, x_r]/𝔪^(d+1)` has tensor rank at most `binom(r + d, r)²`, with the binomial coefficient
written as `(r + d)! / (r! d!)`. -/
theorem main (r d : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (totalDegreeTruncatedPolynomialMultiplication r d R) ≤
      ((r + d).factorial / (r.factorial * d.factorial)) ^ 2 := by
  have h := algebraRank_le_finrank_mul_finrank (R := R)
    (A := TotalDegreeTruncatedPolynomialAlgebras r d R)
  have hdim : finrank R (TotalDegreeTruncatedPolynomialAlgebras r d R) =
      (r + d).factorial / (r.factorial * d.factorial) := by
    rw [finrank_eq_of_basis (TotalDegreeTruncatedPolynomialAlgebras.basis r d R)]
    exact length_totalDegreeMonomials r d
  exact h.trans_eq (by rw [hdim]; ring)

end TotalDegreeTruncatedPolynomialAlgebras.R009072
