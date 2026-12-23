import Catalogue.Support.CliffordLie

/-! The left contraction of the Clifford algebras `Cl_{p,q}(R)`: M001210 (Clifford left
contraction).

The blades `e_S` of `Cl_{p,q}(R)` are indexed by `∑ s ∈ S, 2^(s-1)`, so that `S ⊆ T` holds when
the indices satisfy `a &&& b = a`, and then `T ∖ S` has the index `a ^^^ b`. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The left contraction of `Cl_{p,q}(R)`, the bilinear map with coordinates
`z_U := ∑_{S ⊆ T, T ∖ S = U} (-1)^N(S, T) ε(S) x_S y_T`, where `N(S, T)` counts the pairs
`(s, t) ∈ S × T` with `s > t` and `ε(S)` is `-1` raised to the number of elements of `S` greater
than `p`, the binary digits `s ≥ p` of the index of `S`. -/
noncomputable def cliffordLeftContraction (p q : ℕ) (R : Type*) [CommRing R] :
    CliffordAlgebras p q R →ₗ[R] CliffordAlgebras p q R →ₗ[R] CliffordAlgebras p q R :=
  tensorBilin fun a b c =>
    if (a : ℕ) &&& (b : ℕ) = a ∧ (a : ℕ) ^^^ (b : ℕ) = c then
      (-1) ^ (univ.filter fun st : Fin (p + q) × Fin (p + q) =>
          st.2 < st.1 ∧ (a : ℕ).testBit st.1 ∧ (b : ℕ).testBit st.2).card *
        (-1) ^ (univ.filter fun s : Fin (p + q) => p ≤ (s : ℕ) ∧ (a : ℕ).testBit s).card
    else 0

end Catalogue
