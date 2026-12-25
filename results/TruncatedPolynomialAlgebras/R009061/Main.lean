import OpenTanuki.Algebra.NaiveBounds
import Catalogue.TruncatedPolynomialAlgebras

/-! Over every commutative ring `R` with the strong rank condition, which every nonzero
commutative ring has, multiplication in `R[x]/(x^n)` has tensor rank at most `n²`: expanding both factors in the
basis `1, x, …, x^(n - 1)` writes the product with one multiplication for each pair of basis elements. -/

namespace TruncatedPolynomialAlgebras.R009061

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, multiplication in
`R[x]/(x^n)` has tensor rank at most `n²`. -/
theorem main (n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    haveI := Module.Free.of_basis (TruncatedPolynomialAlgebras.basis n R)
    haveI := Module.Finite.of_basis (TruncatedPolynomialAlgebras.basis n R)
    bilinearRank (truncatedPolynomialMultiplication n R) ≤ n ^ 2 := by
  have := Module.Free.of_basis (TruncatedPolynomialAlgebras.basis n R)
  have := Module.Finite.of_basis (TruncatedPolynomialAlgebras.basis n R)
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := TruncatedPolynomialAlgebras n R)
  rw [finrank_eq_of_basis (TruncatedPolynomialAlgebras.basis n R), ← pow_two] at h
  exact h

end TruncatedPolynomialAlgebras.R009061
