import Catalogue.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! The elementary symmetric polynomials: M001465 (Elementary symmetric polynomials). -/

namespace Catalogue

open MvPolynomial

/-- The elementary symmetric polynomials `e_{n,1}, …, e_{n,n}` in the `n` variables
`a_1, …, a_n`, with `e_{n,k}(a) := ∑_{i₁ < ⋯ < i_k} a_{i₁} ⋯ a_{i_k}` (Mathlib's `esymm`); output
`k - 1` is `e_{n,k}`. -/
noncomputable def elementarySymmetricPolynomials (n : ℕ) (R : Type*) [CommRing R] :
    Fin n → MvPolynomial (Fin n) R :=
  fun k => esymm (Fin n) R (k + 1)

end Catalogue
