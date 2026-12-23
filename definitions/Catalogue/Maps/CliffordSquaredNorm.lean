import Catalogue.Support.CliffordLie

/-! The squared norm of the Clifford algebras `Cl_{p,q}(R)`: M001604 (Clifford squared norm).

Its value is an element of `R`, given as a polynomial map with one coordinate. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The squared norm `N(x) := ⟨x x̃⟩_0 = ∑_S ε(S) x_S^2` of `Cl_{p,q}(R)`, where `ε(S)` is `-1`
raised to the number of elements of `S` greater than `p`, as a polynomial in the coordinates of
`x`. -/
noncomputable def cliffordSquaredNorm (p q : ℕ) (R : Type*) [CommRing R] :
    Fin 1 → MvPolynomial (Fin (2 ^ (p + q))) R :=
  fun _ => ∑ a : Fin (2 ^ (p + q)),
    C ((-1) ^ (univ.filter fun s : Fin (p + q) => p ≤ (s : ℕ) ∧ (a : ℕ).testBit s).card) * X a ^ 2

end Catalogue
