import Catalogue.Basic

/-! Polynomial division with remainder: M001452 (Polynomial division with remainder). -/

namespace Catalogue

open MvPolynomial

/-- Division with remainder of `a = ∑ i < m + n, a_i t^i` by the monic
`b = t^n + b_{n-1}t^{n-1} + ⋯ + b_0`: the coefficients `q_0, …, q_{m-1}` of the quotient and then
`r_0, …, r_{n-1}` of the remainder, the unique polynomials with `a = qb + r`, `deg q < m`, and
`deg r < n`, computed by Mathlib's `divByMonic` and `modByMonic` over the polynomial ring in the
variables `a_0, …, a_{m+n-1}` (variables `0, …, m + n - 1`) and `b_0, …, b_{n-1}` (variables
`m + n, …, m + 2n - 1`). -/
noncomputable def polynomialDivisionWithRemainder (m n : ℕ) (R : Type*) [CommRing R] :
    Fin (m + n) → MvPolynomial (Fin (m + n + n)) R :=
  let a : Polynomial (MvPolynomial (Fin (m + n + n)) R) :=
    ∑ i : Fin (m + n), Polynomial.monomial i (X (Fin.castAdd n i))
  let b : Polynomial (MvPolynomial (Fin (m + n + n)) R) :=
    Polynomial.X ^ n + ∑ l : Fin n, Polynomial.monomial l (X (Fin.natAdd (m + n) l))
  fun k => if (k : ℕ) < m then (a /ₘ b).coeff k else (a %ₘ b).coeff (k - m)

end Catalogue
