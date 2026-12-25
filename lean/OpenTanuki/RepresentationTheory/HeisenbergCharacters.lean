import OpenTanuki.RepresentationTheory.CharacterDegrees
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! The complex characters of the groups of Heisenberg type over a finite field `K` with `q`
elements: groups `G` with coordinates `(a, b, c) ∈ K^n × K^n × K` in which the product is
`(a, b, c)(a', b', c') = (a + a', b + b', c + c' + a · b' + δ(a, b, a', b'))` for a function `δ`.

* Each pair `α, β` of characters of `K^n` gives the linear character `(a, b, c) ↦ α(a) β(b)`, so
  there are `q^{2n}` linear characters.
* Each nontrivial character `ψ` of `K`, together with a twist `μ` with
  `μ(a, b) μ(a', b') = ψ(δ(a, b, a', b')) μ(a + a', b + b')` and `μ(0, 0) = 1`, gives the
  Schrödinger representation on the functions `f : K^n → ℂ`,
  `((a, b, c) f)(x) := μ(a, b) ψ(c + x · b) f(x + a)`. Its character is `q^n ψ(c)` at the central
  elements `(0, 0, c)` and `0` elsewhere, since `∑_x ψ(x · b) = 0` for `b ≠ 0`.

These `q^{2n} + q - 1` representations have orthonormal characters, and their squared degrees
add up to `q^{2n} + (q - 1) q^{2n} = q^{2n+1} = |G|` (`Heisenberg.characterData`). The Heisenberg
groups `H_{2n+1}(q)` have `δ = 0`, and the extraspecial groups `p^{1+2n}_±` are of this type with
`K = 𝔽_p`. -/

namespace OpenTanuki.RepresentationTheory.Heisenberg

open Matrix

variable {G : Type*} [Group G] {K : Type} [Field K] {n : ℕ}

/-- Coordinates of Heisenberg type on a group `G`: a bijection `G ≃ K^n × K^n × K` in which the
identity is `(0, 0, 0)` and the product is
`(a, b, c)(a', b', c') = (a + a', b + b', c + c' + a · b' + δ(a, b, a', b'))`. -/
structure Coords (G : Type*) [Group G] (K : Type) [Field K] (n : ℕ) where
  /-- The coordinates `(a, b, c)` of an element. -/
  equiv : G ≃ (Fin n → K) × (Fin n → K) × K
  /-- The correction `δ(a, b, a', b')` of the central coordinate of a product. -/
  delta : (Fin n → K) → (Fin n → K) → (Fin n → K) → (Fin n → K) → K
  /-- The identity has the coordinates `(0, 0, 0)`. -/
  map_one : equiv 1 = (0, 0, 0)
  /-- The coordinates of a product. -/
  map_mul : ∀ g h, equiv (g * h) = ((equiv g).1 + (equiv h).1, (equiv g).2.1 + (equiv h).2.1,
    (equiv g).2.2 + (equiv h).2.2 + (equiv g).1 ⬝ᵥ (equiv h).2.1 +
      delta (equiv g).1 (equiv g).2.1 (equiv h).1 (equiv h).2.1)

/-- A twist for a character `ψ` of `K`: a function `μ` with `μ(0, 0) = 1` and
`μ(a, b) μ(a', b') = ψ(δ(a, b, a', b')) μ(a + a', b + b')`. -/
structure Twist (C : Coords G K n) (ψ : AddChar K ℂ) where
  /-- The twisting factor `μ(a, b)`. -/
  mu : (Fin n → K) → (Fin n → K) → ℂ
  /-- The factor at the origin is `1`. -/
  mu_zero : mu 0 0 = 1
  /-- The factors multiply up to the correction `δ`. -/
  mu_mul : ∀ a b a' b', mu a b * mu a' b' = ψ (C.delta a b a' b') * mu (a + a') (b + b')

/-- The trivial twist when the correction `δ` vanishes. -/
def Twist.trivial (C : Coords G K n) (hδ : ∀ a b a' b', C.delta a b a' b' = 0)
    (ψ : AddChar K ℂ) : Twist C ψ where
  mu _ _ := 1
  mu_zero := rfl
  mu_mul a b a' b' := by rw [hδ, AddChar.map_zero_eq_one, one_mul]

/-- A character of `K` maps a sum to the product of its values. -/
theorem addChar_map_sum (ψ : AddChar K ℂ) {ι : Type*} (s : Finset ι) (f : ι → K) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

variable [Fintype K] [DecidableEq K]

/-- For a nontrivial character `ψ` of `K`, `∑_{x ∈ K^n} ψ(x · b) = q^n` if `b = 0` and `0`
otherwise. -/
theorem sum_dotProduct (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (b : Fin n → K) :
    ∑ x : Fin n → K, ψ (x ⬝ᵥ b) = if b = 0 then (Fintype.card K : ℂ) ^ n else 0 := by
  have hprim := AddChar.IsPrimitive.of_ne_one hψ
  have h1 (x : Fin n → K) : ψ (x ⬝ᵥ b) = ∏ i, ψ (x i * b i) := addChar_map_sum ψ _ _
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i t => ψ (t * b i))]
  simp_rw [AddChar.sum_mulShift _ hprim]
  split_ifs with hb
  · simp [hb]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    rw [Pi.zero_apply] at hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi, Nat.cast_zero])

omit [DecidableEq K] in
/-- The sum over the group is the sum over the coordinates. -/
theorem sum_eq [Fintype G] (C : Coords G K n) (f : G → ℂ) :
    ∑ g, f g = ∑ a : Fin n → K, ∑ b : Fin n → K, ∑ c : K, f (C.equiv.symm (a, b, c)) := by
  rw [Fintype.sum_equiv C.equiv f (fun p => f (C.equiv.symm p))
    (fun g => by rw [Equiv.symm_apply_apply])]
  simp only [Fintype.sum_prod_type]

section Linear

/-- The linear character `(a, b, c) ↦ α(a) β(b)` for characters `α, β` of `K^n`. -/
noncomputable def linChar (C : Coords G K n) (αβ : AddChar (Fin n → K) ℂ × AddChar (Fin n → K) ℂ) :
    G →* ℂ where
  toFun g := αβ.1 (C.equiv g).1 * αβ.2 (C.equiv g).2.1
  map_one' := by simp [C.map_one]
  map_mul' g h := by
    rw [C.map_mul, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring

omit [Fintype K] [DecidableEq K] in
theorem linChar_apply (C : Coords G K n) (αβ : AddChar (Fin n → K) ℂ × AddChar (Fin n → K) ℂ)
    (g : G) : linChar C αβ g = αβ.1 (C.equiv g).1 * αβ.2 (C.equiv g).2.1 := rfl

omit [Fintype K] [DecidableEq K] in
theorem linChar_injective (C : Coords G K n) : Function.Injective (linChar C) := by
  rintro ⟨α, β⟩ ⟨α', β'⟩ h
  have hα : α = α' := by
    ext a
    have := DFunLike.congr_fun h (C.equiv.symm (a, 0, 0))
    simpa [linChar_apply] using this
  have hβ : β = β' := by
    ext b
    have := DFunLike.congr_fun h (C.equiv.symm (0, b, 0))
    simpa [linChar_apply] using this
  rw [hα, hβ]

end Linear

section Schrodinger

variable (C : Coords G K n) {ψ : AddChar K ℂ}

/-- The twisted Schrödinger representation of a character `ψ`: the matrix of `(a, b, c)` has the
entry `μ(a, b) ψ(c + x · b)` in row `x` and column `x + a`, and zeros elsewhere. -/
noncomputable def schrodinger (τ : Twist C ψ) : G →* Matrix (Fin n → K) (Fin n → K) ℂ where
  toFun g := Matrix.of fun x y =>
    if y = x + (C.equiv g).1 then τ.mu (C.equiv g).1 (C.equiv g).2.1 *
      ψ ((C.equiv g).2.2 + x ⬝ᵥ (C.equiv g).2.1) else 0
  map_one' := by
    ext x y
    simp [C.map_one, τ.mu_zero, Matrix.one_apply, eq_comm]
  map_mul' g h := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (x + (C.equiv g).1)]
    · rw [ite_eq_left rfl, C.map_mul]
      by_cases hy : y = x + (C.equiv g).1 + (C.equiv h).1
      · rw [ite_eq_left (hy.trans (add_assoc _ _ _)), ite_eq_left hy]
        have hm := τ.mu_mul (C.equiv g).1 (C.equiv g).2.1 (C.equiv h).1 (C.equiv h).2.1
        rw [dotProduct_add, add_dotProduct]
        have e1 : (C.equiv g).2.2 + (C.equiv h).2.2 + (C.equiv g).1 ⬝ᵥ (C.equiv h).2.1 +
            C.delta (C.equiv g).1 (C.equiv g).2.1 (C.equiv h).1 (C.equiv h).2.1 +
            (x ⬝ᵥ (C.equiv g).2.1 + x ⬝ᵥ (C.equiv h).2.1) =
            ((C.equiv g).2.2 + x ⬝ᵥ (C.equiv g).2.1) +
              ((C.equiv h).2.2 + (x ⬝ᵥ (C.equiv h).2.1 + (C.equiv g).1 ⬝ᵥ (C.equiv h).2.1)) +
              C.delta (C.equiv g).1 (C.equiv g).2.1 (C.equiv h).1 (C.equiv h).2.1 := by ring
        rw [e1, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
        linear_combination (-(ψ ((C.equiv g).2.2 + x ⬝ᵥ (C.equiv g).2.1) *
          ψ ((C.equiv h).2.2 + (x ⬝ᵥ (C.equiv h).2.1 + (C.equiv g).1 ⬝ᵥ (C.equiv h).2.1)))) * hm
      · rw [ite_eq_right (fun h' => hy (h'.trans (add_assoc _ _ _).symm)), ite_eq_right hy,
          mul_zero]
    · intro z _ hz
      rw [ite_eq_right hz, zero_mul]
    · intro hz
      exact absurd (Finset.mem_univ _) hz

/-- The character of the Schrödinger representation of a nontrivial `ψ` is `q^n ψ(c)` at the
central elements `(0, 0, c)` and vanishes elsewhere. -/
theorem trace_schrodinger (hψ : ψ ≠ 1) (τ : Twist C ψ) (g : G) :
    Matrix.trace (schrodinger C τ g) = if (C.equiv g).1 = 0 then if (C.equiv g).2.1 = 0 then
      (Fintype.card K : ℂ) ^ n * ψ (C.equiv g).2.2 else 0 else 0 := by
  simp only [Matrix.trace, Matrix.diag, schrodinger, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.of_apply]
  by_cases ha : (C.equiv g).1 = 0
  · simp only [ha, add_zero, ite_true]
    simp_rw [AddChar.map_add_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_dotProduct ψ hψ]
    by_cases hb : (C.equiv g).2.1 = 0
    · rw [ite_eq_left hb, ite_eq_left hb, hb, τ.mu_zero]
      ring
    · rw [ite_eq_right hb, ite_eq_right hb, mul_zero, mul_zero]
  · rw [ite_eq_right ha]
    refine Finset.sum_eq_zero fun x _ => ite_eq_right fun h => ha ?_
    simpa using h

end Schrodinger

omit [DecidableEq K] in
/-- Two characters `ψ, φ` of `K` satisfy `∑_c ψ(c) conj(φ(c)) = q` if `ψ = φ` and `0` otherwise. -/
theorem sum_addChar_mul_star (ψ φ : AddChar K ℂ) :
    ∑ c : K, ψ c * star (φ c) = if ψ = φ then (Fintype.card K : ℂ) else 0 := by
  have h (c : K) : ψ c * star (φ c) = (ψ * φ⁻¹) c := by
    rw [AddChar.mul_apply, AddChar.inv_apply, AddChar.map_neg_eq_conj]
    rfl
  simp_rw [h]
  rw [AddChar.sum_eq_ite]
  by_cases hψ : ψ = φ
  · rw [hψ, mul_inv_cancel, ite_eq_left AddChar.one_eq_zero, ite_eq_left rfl]
  · rw [ite_eq_right (fun h' => hψ (mul_inv_eq_one.mp (h'.trans AddChar.one_eq_zero.symm))),
      ite_eq_right hψ]

/-- Let `G` be a finite group with coordinates of Heisenberg type over a finite field `K` with `q`
elements, `G ≃ K^n × K^n × K`, and suppose that every nontrivial character `ψ` of `K` has a twist.
Then `G` has `q^{2n} + q - 1` conjugacy classes, and its irreducible complex characters are
`q^{2n}` of degree `1` and `q - 1` of degree `q^n`. -/
theorem characterData [Fintype G] (C : Coords G K n)
    (τ : ∀ ψ : AddChar K ℂ, ψ ≠ 1 → Twist C ψ) :
    CharacterData G (Fintype.card K ^ (2 * n) + Fintype.card K - 1)
      (Multiset.replicate (Fintype.card K ^ (2 * n)) 1 +
        Multiset.replicate (Fintype.card K - 1) (Fintype.card K ^ n)) := by
  classical
  let q := Fintype.card K
  let L := AddChar (Fin n → K) ℂ × AddChar (Fin n → K) ℂ
  let N := {ψ : AddChar K ℂ // ψ ≠ 1}
  let ρ : L → G →* Matrix (Fin 1) (Fin 1) ℂ := fun a => linearRep (linChar C a)
  let σ : N → G →* Matrix (Fin n → K) (Fin n → K) ℂ := fun ψ => schrodinger C (τ ψ.1 ψ.2)
  have hG : Fintype.card G = q ^ n * q ^ n * q := by
    rw [Fintype.card_congr C.equiv, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin]
    ring
  have hL : Fintype.card L = q ^ (2 * n) := by
    simp only [L, Fintype.card_prod, AddChar.card_eq, Fintype.card_fun, Fintype.card_fin]
    ring
  have hq : 1 ≤ q := Fintype.card_pos
  have hN : Fintype.card N = q - 1 := by
    simp only [N]
    rw [Fintype.card_subtype_compl, AddChar.card_eq, Fintype.card_subtype_eq]
  have hcentre (f : G → ℂ) (ψ : N) : ∑ g, f g * star (Matrix.trace (σ ψ g)) =
      ∑ c : K, f (C.equiv.symm (0, 0, c)) * ((q : ℂ) ^ n * star (ψ.1 c)) := by
    rw [sum_eq C]
    simp only [σ, trace_schrodinger C ψ.2, Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single (0 : Fin n → K)]
    · rw [Finset.sum_eq_single (0 : Fin n → K)]
      · refine Finset.sum_congr rfl fun c _ => ?_
        simp only [ite_true, star_mul, star_pow, star_natCast]
        ring
      · intro b _ hb
        exact Finset.sum_eq_zero fun c _ => by rw [ite_eq_left rfl, ite_eq_right hb, star_zero,
          mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by
        rw [ite_eq_right ha, star_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h11 (a b : L) : ∑ g, Matrix.trace (ρ a g) * star (Matrix.trace (ρ b g)) =
      if a = b then (Fintype.card G : ℂ) else 0 := by
    simp only [ρ, trace_linearRep]
    rw [sum_hom_mul_star]
    by_cases hab : a = b
    · rw [ite_eq_left (congrArg _ hab), ite_eq_left hab]
    · rw [ite_eq_right (fun h => hab (linChar_injective C h)), ite_eq_right hab]
  have h12 (a : L) (ψ : N) : ∑ g, Matrix.trace (ρ a g) * star (Matrix.trace (σ ψ g)) = 0 := by
    rw [hcentre]
    simp only [ρ, trace_linearRep, linChar_apply, Equiv.apply_symm_apply,
      AddChar.map_zero_eq_one, one_mul]
    rw [← Finset.mul_sum, ← star_sum, AddChar.sum_eq_zero_iff_ne_zero.mpr
      (fun h => ψ.2 (h.trans AddChar.one_eq_zero.symm)), star_zero, mul_zero]
  have h22 (ψ φ : N) : ∑ g, Matrix.trace (σ ψ g) * star (Matrix.trace (σ φ g)) =
      if ψ = φ then (Fintype.card G : ℂ) else 0 := by
    rw [hcentre]
    simp only [σ, trace_schrodinger C ψ.2, Equiv.apply_symm_apply, ite_true]
    have hs : ∑ c : K, (q : ℂ) ^ n * ψ.1 c * ((q : ℂ) ^ n * star (φ.1 c)) =
        (q : ℂ) ^ n * (q : ℂ) ^ n * ∑ c : K, ψ.1 c * star (φ.1 c) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [hs, sum_addChar_mul_star, hG]
    by_cases hψφ : ψ = φ
    · rw [ite_eq_left (congrArg Subtype.val hψφ), ite_eq_left hψφ]
      push_cast
      ring
    · rw [ite_eq_right (fun h => hψφ (Subtype.ext h)), ite_eq_right hψφ, mul_zero]
  have hκ : Fintype.card (Fin n → K) = q ^ n := by rw [Fintype.card_fun, Fintype.card_fin]
  have hsum : Fintype.card L * Fintype.card (Fin 1) ^ 2 +
      Fintype.card N * Fintype.card (Fin n → K) ^ 2 = Fintype.card G := by
    rw [hL, hN, hκ, hG, Fintype.card_fin]
    obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [hr, Nat.add_sub_cancel]
    ring
  have hc := CharacterData.of_orthonormal_sum ρ σ h11 h12 h22 hsum
  rw [hL, hN, hκ, Fintype.card_fin] at hc
  have hk : q ^ (2 * n) + (q - 1) = q ^ (2 * n) + q - 1 := by omega
  rwa [hk] at hc

end OpenTanuki.RepresentationTheory.Heisenberg
