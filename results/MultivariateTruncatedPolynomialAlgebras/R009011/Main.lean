import OpenTanuki.Algebra.NaiveBounds
import Catalogue.MultivariateTruncatedPolynomialAlgebras

/-! Over every commutative ring with the strong rank condition, which every nonzero
commutative ring has, multiplication in `R[x, y]/(x^a, y^b)` has tensor rank at most `(a b)²`:
expanding both factors in the basis of the `a b` monomials `x^i y^j` writes the product with one
multiplication for each pair of monomials. -/

namespace MultivariateTruncatedPolynomialAlgebras.R009011

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, multiplication in
`R[x, y]/(x^a, y^b)` has tensor rank at most `(a b)²`. -/
theorem main (a b : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (bivariateTruncatedPolynomialMultiplication a b R) ≤ (a * b) ^ 2 := by
  have h := algebraRank_le_finrank_mul_finrank (R := R)
    (A := MultivariateTruncatedPolynomialAlgebras 2 ![a, b] R)
  have hdim : finrank R (MultivariateTruncatedPolynomialAlgebras 2 ![a, b] R) = a * b := by
    rw [finrank_eq_of_basis (MultivariateTruncatedPolynomialAlgebras.basis 2 ![a, b] R)]
    simp [Fin.prod_univ_two]
  exact h.trans_eq (by rw [hdim]; ring)

end MultivariateTruncatedPolynomialAlgebras.R009011
