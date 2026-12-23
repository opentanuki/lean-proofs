import Catalogue.Basic

/-! Polynomial evaluation: M001450 (Polynomial evaluation). -/

namespace Catalogue

open MvPolynomial

/-- Polynomial evaluation `(a, x) ↦ a(x) := ∑ i ≤ n, a_i x^i` of a polynomial of degree at most
`n`, as a polynomial in the coefficients `a_0, …, a_n` (variables `0, …, n`) and the point `x`
(variable `n + 1`). -/
noncomputable def polynomialEvaluation (n : ℕ) (R : Type*) [CommRing R] :
    Fin 1 → MvPolynomial (Fin (n + 1 + 1)) R :=
  fun _ => ∑ i : Fin (n + 1), X (Fin.castAdd 1 i) * X (Fin.natAdd (n + 1) 0) ^ (i : ℕ)

end Catalogue
