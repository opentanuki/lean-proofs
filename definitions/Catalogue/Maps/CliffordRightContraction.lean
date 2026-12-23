import Catalogue.Support.CliffordLie

/-! The right contraction of the Clifford algebras `Cl_{p,q}(R)`: M001211 (Clifford right
contraction).

The blades `e_S` of `Cl_{p,q}(R)` are indexed by `∑ s ∈ S, 2^(s-1)`, so that `T ⊆ S` holds when
the indices satisfy `a &&& b = b`, and then `S ∖ T` has the index `a ^^^ b`. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The right contraction of `Cl_{p,q}(R)`, the bilinear map with coordinates
`z_U := ∑_{T ⊆ S, S ∖ T = U} (-1)^N(S, T) ε(T) x_S y_T`, where `N(S, T)` counts the pairs
`(s, t) ∈ S × T` with `s > t` and `ε(T)` is `-1` raised to the number of elements of `T` greater
than `p`, the binary digits `t ≥ p` of the index of `T`. -/
noncomputable def cliffordRightContraction (p q : ℕ) (R : Type*) [CommRing R] :
    CliffordAlgebras p q R →ₗ[R] CliffordAlgebras p q R →ₗ[R] CliffordAlgebras p q R :=
  tensorBilin fun a b c =>
    if (a : ℕ) &&& (b : ℕ) = b ∧ (a : ℕ) ^^^ (b : ℕ) = c then
      (-1) ^ (univ.filter fun st : Fin (p + q) × Fin (p + q) =>
          st.2 < st.1 ∧ (a : ℕ).testBit st.1 ∧ (b : ℕ).testBit st.2).card *
        (-1) ^ (univ.filter fun s : Fin (p + q) => p ≤ (s : ℕ) ∧ (b : ℕ).testBit s).card
    else 0

end Catalogue
