import Catalogue.Support.LeibnizNilpotent

/-! The symplectic Block Lie algebras and their bracket: O000217 (Symplectic Block Lie algebras) and
M000467 (Bracket of the symplectic Block Lie algebras).

For a prime `p` and a field `F` of characteristic `p`, the Lie algebra `L(𝔽_p^{2m}, ω)` is given by
its structure constants in the basis `e_α` for the nonzero `α ∈ 𝔽_p^{2m}`, and its product is its
bracket. As in the record, `ω` is the standard form
`ω(α, β) := ∑_{i=1}^m (α_i β_{m+i} - α_{m+i} β_i)`, and the basis is in lexicographic order of
`(α_1, …, α_{2m})` with `0 < 1 < ⋯ < p - 1`: the basis element `e_α` has the index `t - 1` for the
number `t` whose base-`p` digits, most significant first, are `α_1, …, α_{2m}`. The bracket is
proved alternating, but the Jacobi identity is not proved, so no Lie ring instance is given; the
tests check it on basis elements for `m = 1` and `p = 2` only. For `m = 0` the type is the zero
algebra; the record takes `m ≥ 1`. -/

namespace Catalogue

open OpenTanuki Module

namespace SymplecticBlockLieAlgebras

/-- The vector `α ∈ 𝔽_p^{2m}` of the basis element at the index `a`: the base-`p` digits of `a + 1`,
most significant first. -/
def vec (m p a : ℕ) : Fin (2 * m) → ZMod p := fun i => (digitsVec p (2 * m) (a + 1) i : ZMod p)

/-- The standard symplectic form `ω(α, β) := ∑_{i=1}^m (α_i β_{m+i} - α_{m+i} β_i)` on `𝔽_p^{2m}`,
with `α_i` at the index `i - 1`. -/
def omega (m p : ℕ) (α β : Fin (2 * m) → ZMod p) : ZMod p :=
  ∑ i : Fin m, (α ⟨i, by omega⟩ * β ⟨m + i, by omega⟩ - α ⟨m + i, by omega⟩ * β ⟨i, by omega⟩)

/-- The structure constants of `L(𝔽_p^{2m}, ω)`: `[e_α, e_β] := ω(α, β) e_{α+β}`, with `e_0 := 0`,
the value `ω(α, β) ∈ 𝔽_p` read in `R` through its characteristic `p`. -/
def tensor (m p : ℕ) (R : Type*) [CommRing R] [CharP R p] :
    Tensor (p ^ (2 * m) - 1) (p ^ (2 * m) - 1) (p ^ (2 * m) - 1) R :=
  fun a b c =>
    if vec m p c = vec m p a + vec m p b then
      ZMod.castHom (dvd_refl p) R (omega m p (vec m p a) (vec m p b))
    else 0

end SymplecticBlockLieAlgebras

/-- The symplectic Block Lie algebra `L(𝔽_p^{2m}, ω)` over a field `F` of characteristic `p`: the
Lie algebra with basis `e_α` for the nonzero `α ∈ 𝔽_p^{2m}` and bracket
`[e_α, e_β] := ω(α, β) e_{α+β}`, with `e_0 := 0`, the product of this type. For `m = 0` it is the
zero algebra; the record takes `m ≥ 1`. -/
abbrev SymplecticBlockLieAlgebras (m p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    Type _ :=
  StructAlg F (SymplecticBlockLieAlgebras.tensor m p F)

/-- The basis `e_α`, `α ∈ 𝔽_p^{2m} ∖ {0}`, of `L(𝔽_p^{2m}, ω)`, in lexicographic order of `α`. -/
noncomputable def SymplecticBlockLieAlgebras.basis (m p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [CharP F p] : Basis (Fin (p ^ (2 * m) - 1)) F (SymplecticBlockLieAlgebras m p F) :=
  StructAlg.basis

namespace SymplecticBlockLieAlgebras

/-- The form `ω` is alternating. -/
theorem omega_swap (m p : ℕ) (α β : Fin (2 * m) → ZMod p) : omega m p β α = -omega m p α β := by
  simp only [omega, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The bracket of `L(𝔽_p^{2m}, ω)` is alternating. -/
theorem mul_self (m p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p]
    (x : SymplecticBlockLieAlgebras m p F) : x * x = 0 :=
  StructAlg.mul_self_of_tensor
    (fun a b c => by
      simp only [tensor, add_comm (vec m p b)]
      rw [omega_swap m p (vec m p a), map_neg]
      split_ifs <;> simp)
    (fun a c => by
      have : omega m p (vec m p a) (vec m p a) = 0 := by
        simp only [omega]
        exact Finset.sum_eq_zero fun i _ => by ring
      simp [tensor, this]) x

end SymplecticBlockLieAlgebras

/-- The bracket of `L(𝔽_p^{2m}, ω)`, the bilinear map `(x, y) ↦ [x, y]`, the product of
`SymplecticBlockLieAlgebras m p F`. -/
noncomputable def symplecticBlockLieBracket (m p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [CharP F p] :
    SymplecticBlockLieAlgebras m p F →ₗ[F] SymplecticBlockLieAlgebras m p F →ₗ[F]
      SymplecticBlockLieAlgebras m p F :=
  LinearMap.mul F (SymplecticBlockLieAlgebras m p F)

end Catalogue
