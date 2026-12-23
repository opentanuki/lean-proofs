import Catalogue.Basic

/-! Evaluation of a fixed polynomial: M001451 (Evaluation of a fixed polynomial). -/

namespace Catalogue

open MvPolynomial

/-- Evaluation `x ↦ f(x) := ∑ i ≤ n, f_i x^i` of a fixed polynomial `f` of degree `n`, whose
coefficients are constants of the computation, as a polynomial in the point `x`. -/
noncomputable def fixedPolynomialEvaluation (n : ℕ) (R : Type*) [CommRing R] (f : Polynomial R)
    (_hf : f.degree = n) : Fin 1 → MvPolynomial (Fin 1) R :=
  fun _ => ∑ i ∈ Finset.range (n + 1), C (f.coeff i) * X 0 ^ i

end Catalogue
