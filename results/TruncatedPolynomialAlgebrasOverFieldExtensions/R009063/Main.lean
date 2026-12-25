import OpenTanuki.Algebra.NaiveBounds
import Catalogue.TruncatedPolynomialAlgebrasOverFieldExtensions

/-! For a field `K` and a monic polynomial `g` of degree `r` over `K`, multiplication in
`L[t]/(t^l)` with `L := K[y]/(g)` has tensor rank at most `(r l)²` over `K`: expanding both factors in the
basis `y^a t^b` of size `r l` writes the product with one multiplication for each pair of basis elements. -/

namespace TruncatedPolynomialAlgebrasOverFieldExtensions.R009063

open OpenTanuki Catalogue Module

/-- For a field `K` and a polynomial `g` over `K` that is monic of degree `r`,
multiplication in `K[y]/(g)[t]/(t^l)` has tensor rank at most `(r l)²` over `K`. -/
theorem main (r l : ℕ) (K : Type*) [Field K] (g : Polynomial K) (hdeg : g.degree ≤ r)
    (hcoeff : g.coeff r = 1) :
    haveI := Module.Finite.of_basis (TruncatedPolynomialAlgebrasOverFieldExtensions.basis r l K g hdeg hcoeff)
    bilinearRank (truncatedPolynomialMultiplicationOverFieldExtensions l K g) ≤ (r * l) ^ 2 := by
  have := Module.Finite.of_basis (TruncatedPolynomialAlgebrasOverFieldExtensions.basis r l K g hdeg hcoeff)
  have h := algebraRank_le_finrank_mul_finrank (R := K)
    (A := TruncatedPolynomialAlgebrasOverFieldExtensions l K g)
  rw [finrank_eq_of_basis (TruncatedPolynomialAlgebrasOverFieldExtensions.basis r l K g hdeg hcoeff), ← pow_two, mul_comm l r] at h
  exact h

end TruncatedPolynomialAlgebrasOverFieldExtensions.R009063
