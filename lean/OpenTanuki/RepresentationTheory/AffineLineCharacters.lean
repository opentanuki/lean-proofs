import OpenTanuki.RepresentationTheory.CharacterDegrees
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! The complex characters of the affine group `AGL_1(K)` of a finite field `K` with `q` elements,
given by coordinates `(α, β) ∈ K^× × K` with the product `(α, β)(α', β') = (αα', αβ' + β)` of the
maps `x ↦ αx + β`.

* Each character `θ` of `K^×` gives the linear character `(α, β) ↦ θ(α)`, so there are `q - 1`
  linear characters.
* A nontrivial character `ψ` of `K` gives the representation on the functions `f : K^× → ℂ` by
  `((α, β) f)(x) := ψ(xβ) f(xα)`, induced from `ψ` on the translations. Its character is `q - 1` at
  the identity, `-1` at the translations `(1, β)` with `β ≠ 0`, and `0` elsewhere.

These `q` representations have orthonormal characters, and their squared degrees add up to
`(q - 1) + (q - 1)^2 = q(q - 1) = |G|`, so `AGL_1(q)` has `q` conjugacy classes
(`AffineLine.characterData`). -/

namespace OpenTanuki.RepresentationTheory.AffineLine

variable {G : Type*} [Group G] {K : Type*} [Field K]

/-- Coordinates of an affine group of the line: a bijection `G ≃ K^× × K` in which the identity is
`(1, 0)` and the product is `(α, β)(α', β') = (αα', αβ' + β)`. -/
structure Coords (G : Type*) [Group G] (K : Type*) [Field K] where
  /-- The coordinates `(α, β)` of the map `x ↦ αx + β`. -/
  equiv : G ≃ Kˣ × K
  /-- The identity has the coordinates `(1, 0)`. -/
  map_one : equiv 1 = (1, 0)
  /-- The coordinates of a product. -/
  map_mul : ∀ g h, equiv (g * h) =
    ((equiv g).1 * (equiv h).1, ((equiv g).1 : K) * (equiv h).2 + (equiv g).2)

/-- The linear character `(α, β) ↦ θ(α)` of a character `θ` of `K^×`. -/
noncomputable def linChar (C : Coords G K) (θ : AddChar (Additive Kˣ) ℂ) : G →* ℂ where
  toFun g := θ (Additive.ofMul (C.equiv g).1)
  map_one' := by rw [C.map_one]; exact θ.map_zero_eq_one
  map_mul' g h := by rw [C.map_mul, ofMul_mul, AddChar.map_add_eq_mul]

theorem linChar_injective (C : Coords G K) : Function.Injective (linChar C) := by
  intro θ θ' h
  ext u
  have := DFunLike.congr_fun h (C.equiv.symm (Additive.toMul u, 0))
  simpa [linChar] using this

/-- The representation of degree `q - 1` induced from a character `ψ` of the translations: the
matrix of `(α, β)` has the entry `ψ(xβ)` in row `x` and column `xα`, and zeros elsewhere. -/
noncomputable def indRep [DecidableEq K] [Fintype K] (C : Coords G K) (ψ : AddChar K ℂ) :
    G →* Matrix Kˣ Kˣ ℂ where
  toFun g := Matrix.of fun x y => if y = x * (C.equiv g).1 then ψ (x * (C.equiv g).2) else 0
  map_one' := by
    ext x y
    simp [C.map_one, Matrix.one_apply, eq_comm]
  map_mul' g h := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.of_apply, C.map_mul]
    rw [Finset.sum_eq_single (x * (C.equiv g).1)]
    · rw [ite_eq_left rfl]
      by_cases hy : y = x * (C.equiv g).1 * (C.equiv h).1
      · rw [ite_eq_left (hy.trans (mul_assoc _ _ _)), ite_eq_left hy, ← AddChar.map_add_eq_mul]
        congr 1
        push_cast
        ring
      · rw [ite_eq_right (fun h' => hy (h'.trans (mul_assoc _ _ _).symm)), ite_eq_right hy,
          mul_zero]
    · intro z _ hz
      rw [ite_eq_right hz, zero_mul]
    · intro hz
      exact absurd (Finset.mem_univ _) hz

variable [Fintype K] [DecidableEq K]

/-- A sum over `K^×` is the sum over `K` without the term at `0`. -/
theorem sum_units (f : K → ℂ) : ∑ x : Kˣ, f x = ∑ y : K, f y - f 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), add_sub_cancel_left]
  refine Finset.sum_bij (fun x _ => (x : K)) (fun x _ => Finset.mem_erase.mpr
    ⟨x.ne_zero, Finset.mem_univ _⟩) (fun x _ y _ h => Units.ext h) (fun y hy => ?_)
    (fun _ _ => rfl)
  exact ⟨Units.mk0 y (Finset.ne_of_mem_erase hy), Finset.mem_univ _, rfl⟩

/-- The character of the induced representation of a nontrivial `ψ`: it is `q - 1` at the
identity, `-1` at the other translations, and `0` off the translations. -/
theorem trace_indRep (C : Coords G K) {ψ : AddChar K ℂ} (hψ : ψ ≠ 1) (g : G) :
    Matrix.trace (indRep C ψ g) = if (C.equiv g).1 = 1 then
      (if (C.equiv g).2 = 0 then (Fintype.card K : ℂ) else 0) - 1 else 0 := by
  simp only [Matrix.trace, Matrix.diag, indRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply]
  by_cases ha : (C.equiv g).1 = 1
  · simp only [ha, mul_one, ite_true]
    rw [sum_units (fun y => ψ (y * (C.equiv g).2)), AddChar.sum_mulShift _
      (AddChar.IsPrimitive.of_ne_one hψ), zero_mul, AddChar.map_zero_eq_one]
    split_ifs <;> simp
  · rw [ite_eq_right ha]
    refine Finset.sum_eq_zero fun x _ => ite_eq_right fun h => ha ?_
    have h' : x * 1 = x * (C.equiv g).1 := by rw [mul_one]; exact h
    exact (mul_left_cancel h').symm

/-- The sum over the group is the sum over the coordinates. -/
theorem sum_eq [Fintype G] (C : Coords G K) (f : G → ℂ) :
    ∑ g, f g = ∑ α : Kˣ, ∑ β : K, f (C.equiv.symm (α, β)) := by
  rw [Fintype.sum_equiv C.equiv f (fun p => f (C.equiv.symm p))
    (fun g => by rw [Equiv.symm_apply_apply])]
  exact Fintype.sum_prod_type _

/-- Let `G` be a finite group with coordinates of an affine group of the line over a finite field
`K` with `q` elements, `G ≃ K^× × K`. Then `G` has `q` conjugacy classes, and its irreducible
complex characters are `q - 1` of degree `1` and one of degree `q - 1`. -/
theorem characterData [Fintype G] (C : Coords G K) :
    CharacterData G (Fintype.card K)
      (Multiset.replicate (Fintype.card K - 1) 1 + Multiset.replicate 1 (Fintype.card K - 1)) := by
  classical
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AddChar K ℂ, ψ ≠ 1 := by
    have : 1 < Fintype.card (AddChar K ℂ) := by rw [AddChar.card_eq]; omega
    obtain ⟨ψ, hψ⟩ := Fintype.exists_ne_of_one_lt_card this 1
    exact ⟨ψ, hψ⟩
  let L := AddChar (Additive Kˣ) ℂ
  let ρ : L → G →* Matrix (Fin 1) (Fin 1) ℂ := fun θ => linearRep (linChar C θ)
  let σ : Unit → G →* Matrix Kˣ Kˣ ℂ := fun _ => indRep C ψ
  have hU : Fintype.card Kˣ = q - 1 := Fintype.card_units K
  have hG : Fintype.card G = (q - 1) * q := by
    rw [Fintype.card_congr C.equiv, Fintype.card_prod, hU]
  have hL : Fintype.card L = q - 1 := by
    simp only [L, AddChar.card_eq]
    exact (Fintype.card_congr Additive.ofMul.symm).trans hU
  have hcentre (f : G → ℂ) : ∑ g, f g * star (Matrix.trace (indRep C ψ g)) =
      ∑ β : K, f (C.equiv.symm (1, β)) * ((if β = 0 then (q : ℂ) else 0) - 1) := by
    rw [sum_eq C]
    simp only [trace_indRep C hψ, Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single (1 : Kˣ)]
    · refine Finset.sum_congr rfl fun β _ => ?_
      rw [ite_eq_left rfl]
      congr 1
      split_ifs <;> simp [q]
    · intro α _ hα
      exact Finset.sum_eq_zero fun β _ => by rw [ite_eq_right hα, star_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsum0 : ∑ β : K, ((if β = 0 then (q : ℂ) else 0) - 1) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ (0 : K), ite_eq_left
      (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sub_self]
  have h11 (θ θ' : L) : ∑ g, Matrix.trace (ρ θ g) * star (Matrix.trace (ρ θ' g)) =
      if θ = θ' then (Fintype.card G : ℂ) else 0 := by
    simp only [ρ, trace_linearRep]
    rw [sum_hom_mul_star]
    by_cases h : θ = θ'
    · rw [ite_eq_left (congrArg _ h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (linChar_injective C h')), ite_eq_right h]
  have h12 (θ : L) (u : Unit) : ∑ g, Matrix.trace (ρ θ g) * star (Matrix.trace (σ u g)) = 0 := by
    simp only [ρ, σ, trace_linearRep]
    rw [hcentre]
    simp only [linChar, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.apply_symm_apply, ofMul_one,
      AddChar.map_zero_eq_one, one_mul]
    exact hsum0
  have h22 (u u' : Unit) : ∑ g, Matrix.trace (σ u g) * star (Matrix.trace (σ u' g)) =
      if u = u' then (Fintype.card G : ℂ) else 0 := by
    rw [ite_eq_left (Subsingleton.elim u u'), hG]
    simp only [σ]
    rw [hcentre]
    simp only [trace_indRep C hψ, Equiv.apply_symm_apply, ite_true]
    change ∑ β : K, ((if β = 0 then (q : ℂ) else 0) - 1) * ((if β = 0 then (q : ℂ) else 0) - 1) = _
    have hterm (β : K) : ((if β = 0 then (q : ℂ) else 0) - 1) *
        ((if β = 0 then (q : ℂ) else 0) - 1) = 1 + (if β = 0 then (q : ℂ) ^ 2 - 2 * q else 0) := by
      split_ifs <;> ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hq1 : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    push_cast [hq1]
    ring
  have hsum : Fintype.card L * Fintype.card (Fin 1) ^ 2 +
      Fintype.card Unit * Fintype.card Kˣ ^ 2 = Fintype.card G := by
    rw [hL, hU, hG, Fintype.card_fin, Fintype.card_unit]
    obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [hr, Nat.add_sub_cancel]
    ring
  have hc := CharacterData.of_orthonormal_sum ρ σ h11 h12 h22 hsum
  rw [hL, hU, Fintype.card_fin, Fintype.card_unit, Nat.sub_add_cancel (by omega)] at hc
  exact hc

end OpenTanuki.RepresentationTheory.AffineLine
