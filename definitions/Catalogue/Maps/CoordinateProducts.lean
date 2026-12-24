import Catalogue.Basic

/-! Three products of the loops share given by structure tensors on coordinate spaces: M002261
(Brandt semigroup contracted multiplication), M002262 (Free monoid algebra homogeneous product), and
M002263 (Bicyclic monoid algebra box product). -/

namespace Catalogue

open OpenTanuki

/-- The structure tensor of the contracted algebra `R₀[B(G, n)] = M_n(R[G])` for a numbering `e` of
the `s` elements of `G`, in the coordinates of the basis `[(i, g, j)]` with the index
`(i s + e g) n + j`: the entry is `1` when the first factor is `(i, g, j)`, the second `(j, h, l)`,
and the output `(i, gh, l)`, and `0` otherwise. -/
def brandtContractedTensor (G : Type*) [Group G] {s : ℕ} (e : G ≃ Fin s) (n : ℕ) (R : Type*)
    [CommRing R] : Tensor (n * s * n) (n * s * n) (n * s * n) R :=
  fun a b c =>
    let i₁ := a.val / (s * n); let g₁ := a.val / n % s; let j₁ := a.val % n
    let i₂ := b.val / (s * n); let g₂ := b.val / n % s; let j₂ := b.val % n
    let i₃ := c.val / (s * n); let g₃ := c.val / n % s; let j₃ := c.val % n
    if h : g₁ < s ∧ g₂ < s ∧ g₃ < s then
      if i₁ = i₃ ∧ j₁ = i₂ ∧ j₂ = j₃ ∧ e (e.symm ⟨g₁, h.1⟩ * e.symm ⟨g₂, h.2.1⟩) = ⟨g₃, h.2.2⟩ then 1
      else 0
    else 0

/-- The contracted multiplication of the Brandt semigroup algebra, the product of `M_n(R[G])` in the
coordinates `x_{i,g,j}` of the basis `[(i, g, j)]`, numbered `(i s + e g) n + j`:
`z_{i,f,l} = Σ_j Σ_{gh = f} x_{i,g,j} y_{j,h,l}`. -/
def brandtSemigroupContractedMultiplication (G : Type*) [Group G] {s : ℕ} (e : G ≃ Fin s) (n : ℕ)
    (R : Type*) [CommRing R] :
    (Fin (n * s * n) → R) →ₗ[R] (Fin (n * s * n) → R) →ₗ[R] (Fin (n * s * n) → R) :=
  tensorBilin (brandtContractedTensor G e n R)

/-- The homogeneous product of the free monoid algebra on `k` letters in degrees `a` and `b`:
`w_{s k^b + t} = u_s v_t`, the concatenation of the word numbered `s` of length `a` and the word
numbered `t` of length `b`, with words numbered lexicographically. -/
def freeMonoidAlgebraHomogeneousProduct (k a b : ℕ) (R : Type*) [CommRing R] :
    (Fin (k ^ a) → R) →ₗ[R] (Fin (k ^ b) → R) →ₗ[R] (Fin (k ^ (a + b)) → R) :=
  tensorBilin fun s t c => if c.val = s.val * k ^ b + t.val then 1 else 0

/-- The product of the bicyclic monoid algebra on the box of normal forms `q^a p^b` with `a, b < n`:
`[q^a p^b][q^c p^d] = [q^(a + max(b, c) - b) p^(d + max(b, c) - c)]`, with the inputs numbered
`a n + b` and the output `α (2n - 1) + β`. -/
def bicyclicMonoidAlgebraBoxProduct (n : ℕ) (R : Type*) [CommRing R] :
    (Fin (n ^ 2) → R) →ₗ[R] (Fin (n ^ 2) → R) →ₗ[R] (Fin ((2 * n - 1) ^ 2) → R) :=
  tensorBilin fun u v w =>
    let a := u.val / n; let b := u.val % n; let c := v.val / n; let d := v.val % n
    if w.val = (a + max b c - b) * (2 * n - 1) + (d + max b c - c) then 1 else 0

end Catalogue
