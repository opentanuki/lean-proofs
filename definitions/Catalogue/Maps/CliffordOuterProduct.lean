import Catalogue.Support.CliffordLie

/-! The outer product of the Clifford algebras `Cl_{p,q}(R)`: M001209 (Clifford outer product).

The blades `e_S` of `Cl_{p,q}(R)` are indexed by `∑ s ∈ S, 2^(s-1)`, so that disjoint sets have
indices without a common binary digit and their union has the bitwise or of the indices as index. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The outer product of `Cl_{p,q}(R)`, the bilinear map with coordinates
`z_U := ∑_{S ∪ T = U, S ∩ T = ∅} (-1)^N(S, T) x_S y_T`, where `N(S, T)` counts the pairs
`(s, t) ∈ S × T` with `s > t`: the products of blades with disjoint index sets. -/
noncomputable def cliffordOuterProduct (p q : ℕ) (R : Type*) [CommRing R] :
    CliffordAlgebras p q R →ₗ[R] CliffordAlgebras p q R →ₗ[R] CliffordAlgebras p q R :=
  tensorBilin fun a b c =>
    if (a : ℕ) &&& (b : ℕ) = 0 ∧ (a : ℕ) ||| (b : ℕ) = c then
      (-1) ^ (univ.filter fun st : Fin (p + q) × Fin (p + q) =>
        st.2 < st.1 ∧ (a : ℕ).testBit st.1 ∧ (b : ℕ).testBit st.2).card
    else 0

end Catalogue
