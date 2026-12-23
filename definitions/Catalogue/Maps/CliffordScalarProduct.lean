import Catalogue.Support.CliffordLie

/-! The scalar product of the Clifford algebras `Cl_{p,q}(R)`: M001212 (Clifford scalar product).

Its value is an element of `R`, given as a vector with one coordinate. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The scalar product `x * y := ⟨xy⟩_0 = ∑_S (-1)^(|S|(|S|-1)/2) ε(S) x_S y_S` of `Cl_{p,q}(R)`,
where `|S|` is the number of elements of `S` and `ε(S)` is `-1` raised to the number of elements of
`S` greater than `p`, as a bilinear map to vectors with one coordinate. -/
noncomputable def cliffordScalarProduct (p q : ℕ) (R : Type*) [CommRing R] :
    CliffordAlgebras p q R →ₗ[R] CliffordAlgebras p q R →ₗ[R] (Fin 1 → R) :=
  tensorBilin fun a b _ =>
    if a = b then
      (-1) ^ ((univ.filter fun s : Fin (p + q) => (a : ℕ).testBit s).card *
          ((univ.filter fun s : Fin (p + q) => (a : ℕ).testBit s).card - 1) / 2) *
        (-1) ^ (univ.filter fun s : Fin (p + q) => p ≤ (s : ℕ) ∧ (a : ℕ).testBit s).card
    else 0

end Catalogue
