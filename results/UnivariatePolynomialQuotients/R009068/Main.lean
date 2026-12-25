import OpenTanuki.Algebra.NaiveBounds
import Catalogue.UnivariatePolynomialQuotients

/-! Over every commutative ring `R` with the strong rank condition, which every nonzero
commutative ring has, and for every monic polynomial `f` of degree `n`, multiplication in
`R[x]/(f)` has tensor rank at most `n²`: expanding both factors in the
basis `1, x, …, x^(n - 1)` writes the product with one multiplication for each pair of basis elements. -/

namespace UnivariatePolynomialQuotients.R009068

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition and for every
polynomial `f` over `R` that is monic of degree `n`, multiplication in `R[x]/(f)` has tensor rank
at most `n²`. -/
theorem main (n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] (f : Polynomial R)
    (hdeg : f.degree ≤ n) (hcoeff : f.coeff n = 1) :
    haveI := Module.Free.of_basis (UnivariatePolynomialQuotients.basis n R f hdeg hcoeff)
    haveI := Module.Finite.of_basis (UnivariatePolynomialQuotients.basis n R f hdeg hcoeff)
    bilinearRank (univariatePolynomialQuotientMultiplication R f) ≤ n ^ 2 := by
  have := Module.Free.of_basis (UnivariatePolynomialQuotients.basis n R f hdeg hcoeff)
  have := Module.Finite.of_basis (UnivariatePolynomialQuotients.basis n R f hdeg hcoeff)
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := UnivariatePolynomialQuotients R f)
  rw [finrank_eq_of_basis (UnivariatePolynomialQuotients.basis n R f hdeg hcoeff), ← pow_two] at h
  exact h

end UnivariatePolynomialQuotients.R009068
