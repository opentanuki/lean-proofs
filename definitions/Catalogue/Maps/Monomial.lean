import Catalogue.Basic

/-! The monomial map: M001470 (Monomial). -/

namespace Catalogue

open MvPolynomial

/-- The monomial `x^a := x_1^{a_1} ⋯ x_n^{a_n}` with the exponent vector `a`, as a polynomial map
from `R^n` to `R`. The record asks for positive exponents; the definition accepts every exponent
vector. -/
noncomputable def monomial (n : ℕ) (a : Fin n → ℕ) (R : Type*) [CommRing R] :
    Fin 1 → MvPolynomial (Fin n) R :=
  fun _ => ∏ i, X i ^ a i

end Catalogue
