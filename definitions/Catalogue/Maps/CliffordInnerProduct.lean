import Catalogue.Support.CliffordLie

/-! The inner product of the Clifford algebras `Cl_{p,q}(R)`: M001213 (Clifford inner product).

The blades `e_S` of `Cl_{p,q}(R)` are indexed by `∑ s ∈ S, 2^(s-1)`, so that `S ⊆ T` or `T ⊆ S`
holds when the indices satisfy `a &&& b = a` or `a &&& b = b`. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The inner product of `Cl_{p,q}(R)`, the bilinear map with coordinates
`z_U := ∑_{S △ T = U, S ⊆ T or T ⊆ S} (-1)^N(S, T) ε(S ∩ T) x_S y_T`: the products of blades one of
whose index sets contains the other, with the signs `CliffordAlgebras.sign` of the product. -/
noncomputable def cliffordInnerProduct (p q : ℕ) (R : Type*) [CommRing R] :
    CliffordAlgebras p q R →ₗ[R] CliffordAlgebras p q R →ₗ[R] CliffordAlgebras p q R :=
  tensorBilin fun a b c =>
    if (a : ℕ) ^^^ (b : ℕ) = c ∧ ((a : ℕ) &&& (b : ℕ) = a ∨ (a : ℕ) &&& (b : ℕ) = b) then
      CliffordAlgebras.sign p q R a b
    else 0

end Catalogue
