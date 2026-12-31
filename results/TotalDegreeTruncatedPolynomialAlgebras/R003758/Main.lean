import Catalogue.TotalDegreeTruncatedPolynomialAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import Catalogue.Properties.TotalDegreeTruncatedPolynomialAlgebras
import OpenTanuki.Bilinear.NaiveBounds

namespace TotalDegreeTruncatedPolynomialAlgebras.R003758
open OpenTanuki Catalogue

/-! Multiplication in `F[x_1, …, x_r]/𝔪^3` with coefficients `a_0, a_i, a_ij` and `b_0, b_i, b_ij` uses
the products `a_0 b_0`, `P_i := (a_0 + a_i)(b_0 + b_i)`, `Q_i := a_i b_i`, and for `i ≤ j`
`R_ij := (a_0 + a_ij)(b_0 + b_ij)` and `S_ij := a_ij b_ij`, and for `i < j`
`T_ij := (a_i + a_j)(b_i + b_j)`: the coordinates of the product are `a_0 b_0`,
`P_i - a_0 b_0 - Q_i` at `x_i`, `R_ii - a_0 b_0 - S_ii + Q_i` at `x_i^2`, and
`R_ij - a_0 b_0 - S_ij + T_ij - Q_i - Q_j` at `x_i x_j`. These are `1 + r + 3r(r+1)/2` products. -/

/-- The exponent vector of `x_i`. -/
def ev {r : ℕ} (i : Fin r) : Fin r → ℕ := Pi.single i 1

theorem ev_apply {r : ℕ} (i k : Fin r) : ev i k = if k = i then 1 else 0 := by
  simp [ev, Pi.single_apply]

theorem ev_inj {r : ℕ} {i j : Fin r} : ev i = ev j ↔ i = j := by
  constructor
  · intro h
    have := congrFun h i
    rw [ev_apply, ev_apply] at this
    by_contra hij
    simp [hij] at this
  · rintro rfl; rfl

theorem sum_ev {r : ℕ} (i : Fin r) : ∑ k, ev i k = 1 := by
  simp [ev]

theorem ev_ne_zero {r : ℕ} (i : Fin r) : ev i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [ev] at this

theorem ev_add_ne_zero {r : ℕ} (i j : Fin r) : ev i + ev j ≠ 0 := by
  intro h
  have := congrFun h i
  simp [ev] at this

theorem ev_add_ne_ev {r : ℕ} (i j k : Fin r) : ev i + ev j ≠ ev k := by
  intro h
  have := congrArg (fun u : Fin r → ℕ => ∑ t, u t) h
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_ev] at this
  omega

theorem ev_add_inj {r : ℕ} {i j k l : Fin r} :
    ev i + ev j = ev k + ev l ↔ (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  constructor
  · intro h
    have hi := congrFun h i
    simp only [Pi.add_apply, ev_apply] at hi
    by_cases h1 : i = k
    · subst h1
      left
      exact ⟨rfl, ev_inj.mp (add_left_cancel h)⟩
    · have h3 : i = l := by
        by_contra h3
        simp [h1, h3] at hi
      subst h3
      right
      refine ⟨rfl, ev_inj.mp ?_⟩
      rw [add_comm (ev k)] at h
      exact add_left_cancel h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

theorem le_ev {r : ℕ} {u : Fin r → ℕ} {k : Fin r} (hu : u ≤ ev k) : u = 0 ∨ u = ev k := by
  have h0 : ∀ t, t ≠ k → u t = 0 := fun t ht => by
    have := hu t; simp only [ev_apply, ht, ↓reduceIte] at this; omega
  have hk : u k ≤ 1 := by have := hu k; simpa [ev_apply] using this
  rcases (by omega : u k = 0 ∨ u k = 1) with h | h
  · left; funext t; by_cases ht : t = k
    · subst ht; simpa using h
    · simpa using h0 t ht
  · right; funext t; rw [ev_apply]; by_cases ht : t = k
    · subst ht; simpa using h
    · simp only [ht, ↓reduceIte]; exact h0 t ht

theorem le_two_ev {r : ℕ} {u : Fin r → ℕ} {k : Fin r} (hu : u ≤ ev k + ev k) :
    u = 0 ∨ u = ev k ∨ u = ev k + ev k := by
  have h0 : ∀ t, t ≠ k → u t = 0 := fun t ht => by
    have := hu t; simp only [Pi.add_apply, ev_apply, ht, ↓reduceIte] at this; omega
  have hk : u k ≤ 2 := by have := hu k; simpa [ev_apply] using this
  have e : ∀ c : ℕ, u k = c → u = fun t => if t = k then c else 0 := fun c hc => by
    funext t; by_cases ht : t = k
    · subst ht; simp [hc]
    · simp [ht, h0 t ht]
  rcases (by omega : u k = 0 ∨ u k = 1 ∨ u k = 2) with h | h | h
  · left; rw [e 0 h]; funext t; simp
  · right; left; rw [e 1 h]; funext t; simp [ev_apply]
  · right; right; rw [e 2 h]; funext t; simp only [Pi.add_apply, ev_apply]; split_ifs <;> rfl

theorem le_ev_add {r : ℕ} {u : Fin r → ℕ} {k l : Fin r} (hkl : k ≠ l) (hu : u ≤ ev k + ev l) :
    u = 0 ∨ u = ev k ∨ u = ev l ∨ u = ev k + ev l := by
  have h0 : ∀ t, t ≠ k → t ≠ l → u t = 0 := fun t h1 h2 => by
    have := hu t; simp only [Pi.add_apply, ev_apply, h1, h2, ↓reduceIte] at this; omega
  have hk : u k ≤ 1 := by have := hu k; simpa [ev_apply, hkl] using this
  have hl : u l ≤ 1 := by have := hu l; simpa [ev_apply, Ne.symm hkl] using this
  have e : ∀ c d : ℕ, u k = c → u l = d →
      u = fun t => if t = k then c else if t = l then d else 0 := fun c d hc hd => by
    funext t; by_cases h1 : t = k
    · subst h1; simp [hc]
    · by_cases h2 : t = l
      · subst h2; simp [h1, hd]
      · simp [h1, h2, h0 t h1 h2]
  rcases (by omega : u k = 0 ∨ u k = 1) with h | h <;>
    rcases (by omega : u l = 0 ∨ u l = 1) with h' | h'
  · left; rw [e 0 0 h h']; funext t; simp
  · right; right; left; rw [e 0 1 h h']; funext t; simp only [ev_apply]
    split_ifs <;> simp_all
  · right; left; rw [e 1 0 h h']; funext t; simp only [ev_apply]
    split_ifs <;> simp_all
  · right; right; right; rw [e 1 1 h h']; funext t; simp only [Pi.add_apply, ev_apply]
    split_ifs <;> simp_all

theorem le_ev_zero {r : ℕ} {u : Fin r → ℕ} (hu : u ≤ 0) : u = 0 := by
  funext t; have := hu t; simp only [Pi.zero_apply] at this ⊢; omega

theorem le_of_add {r : ℕ} {u v w : Fin r → ℕ} (h : u + v = w) : u ≤ w := by
  intro t
  have := congrFun h t
  simp only [Pi.add_apply] at this
  show u t ≤ w t
  omega

theorem ind_decomp {r : ℕ} (K : Type*) [Field K] (u v w : Fin r → ℕ)
    (D : Finset ((Fin r → ℕ) × (Fin r → ℕ))) (hD : ∀ p ∈ D, p.1 + p.2 = w)
    (hc : u + v = w → (u, v) ∈ D) :
    (if u + v = w then 1 else 0 : K) =
      ∑ p ∈ D, (if u = p.1 then 1 else 0) * (if v = p.2 then 1 else 0) := by
  have e : ∀ p : (Fin r → ℕ) × (Fin r → ℕ),
      ((if u = p.1 then 1 else 0) * (if v = p.2 then 1 else 0) : K) = if (u, v) = p then 1 else 0 := by
    intro p
    rw [ite_zero_mul_ite_zero, mul_one]
    congr 1
    apply propext
    constructor
    · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
    · rintro rfl; exact ⟨rfl, rfl⟩
  rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_ite_eq]
  by_cases h : u + v = w
  · simp [h, hc h]
  · have : (u, v) ∉ D := fun hm => h (hD _ hm)
    simp [h, this]

theorem ind_zero {r : ℕ} (K : Type*) [Field K] (u v : Fin r → ℕ) :
    (if u + v = 0 then 1 else 0 : K) = (if u = 0 then 1 else 0) * (if v = 0 then 1 else 0) := by
  rw [ind_decomp K u v 0 {(0, 0)} (by simp) ?_, Finset.sum_singleton]
  intro h
  rcases le_ev_zero (le_of_add h) with rfl
  simp only [zero_add] at h
  simp [h]

theorem ind_ev {r : ℕ} (K : Type*) [Field K] (u v : Fin r → ℕ) (k : Fin r) :
    (if u + v = ev k then 1 else 0 : K) =
      (if u = 0 then 1 else 0) * (if v = ev k then 1 else 0) +
        (if u = ev k then 1 else 0) * (if v = 0 then 1 else 0) := by
  have hne : ((0 : Fin r → ℕ), ev k) ≠ (ev k, 0) := by
    simp only [ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h.symm (ev_ne_zero k)
  rw [ind_decomp K u v (ev k) {(0, ev k), (ev k, 0)} (by simp) ?_, Finset.sum_pair hne]
  intro h
  rcases le_ev (le_of_add h) with rfl | rfl
  · simp only [zero_add] at h; simp [h]
  · have hv : v = 0 := add_left_cancel (h.trans (add_zero _).symm)
    simp [hv]

theorem ind_two {r : ℕ} (K : Type*) [Field K] (u v : Fin r → ℕ) (k : Fin r) :
    (if u + v = ev k + ev k then 1 else 0 : K) =
      (if u = 0 then 1 else 0) * (if v = ev k + ev k then 1 else 0) +
        ((if u = ev k then 1 else 0) * (if v = ev k then 1 else 0) +
        (if u = ev k + ev k then 1 else 0) * (if v = 0 then 1 else 0)) := by
  have h1 : ((0 : Fin r → ℕ), ev k + ev k) ∉ ({(ev k, ev k), (ev k + ev k, 0)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun h => absurd h.symm (ev_ne_zero k), fun h => absurd h.symm (ev_add_ne_zero k k)⟩
  have h2 : (ev k, ev k) ≠ (ev k + ev k, (0 : Fin r → ℕ)) := by
    simp only [ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h.symm (ev_add_ne_ev k k k)
  rw [ind_decomp K u v (ev k + ev k) {(0, ev k + ev k), (ev k, ev k), (ev k + ev k, 0)}
    (by simp) ?_, Finset.sum_insert h1, Finset.sum_pair h2]
  intro h
  rcases le_two_ev (le_of_add h) with rfl | rfl | rfl
  · simp only [zero_add] at h; simp [h]
  · have hv : v = ev k := add_left_cancel h
    simp [hv]
  · have hv : v = 0 := add_left_cancel (h.trans (add_zero _).symm)
    simp [hv]

theorem ind_pair {r : ℕ} (K : Type*) [Field K] (u v : Fin r → ℕ) (k l : Fin r) (hkl : k ≠ l) :
    (if u + v = ev k + ev l then 1 else 0 : K) =
      (if u = 0 then 1 else 0) * (if v = ev k + ev l then 1 else 0) +
        ((if u = ev k then 1 else 0) * (if v = ev l then 1 else 0) +
        ((if u = ev l then 1 else 0) * (if v = ev k then 1 else 0) +
        (if u = ev k + ev l then 1 else 0) * (if v = 0 then 1 else 0))) := by
  have e1 : ev k ≠ ev l := fun h => hkl (ev_inj.mp h)
  have h1 : ((0 : Fin r → ℕ), ev k + ev l) ∉
      ({(ev k, ev l), (ev l, ev k), (ev k + ev l, 0)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun h => absurd h.symm (ev_ne_zero k), fun h => absurd h.symm (ev_ne_zero l),
      fun h => absurd h.symm (ev_add_ne_zero k l)⟩
  have h2 : (ev k, ev l) ∉ ({(ev l, ev k), (ev k + ev l, 0)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun h => absurd h e1, fun h => absurd h.symm (ev_add_ne_ev k l k)⟩
  have h3 : (ev l, ev k) ≠ (ev k + ev l, (0 : Fin r → ℕ)) := by
    simp only [ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h.symm (ev_add_ne_ev k l l)
  rw [ind_decomp K u v (ev k + ev l) {(0, ev k + ev l), (ev k, ev l), (ev l, ev k), (ev k + ev l, 0)}
    (by simp [add_comm]) ?_, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair h3]
  intro h
  rcases le_ev_add hkl (le_of_add h) with rfl | rfl | rfl | rfl
  · simp only [zero_add] at h; simp [h]
  · have hv : v = ev l := add_left_cancel h
    simp [hv]
  · have hv : v = ev k := add_left_cancel (h.trans (add_comm _ _))
    simp [hv]
  · have hv : v = 0 := add_left_cancel (h.trans (add_zero _).symm)
    simp [hv]

theorem shape {r : ℕ} (γ : Fin r → ℕ) (hγ : ∑ t, γ t ≤ 2) :
    γ = 0 ∨ (∃ k, γ = ev k) ∨ (∃ k, γ = ev k + ev k) ∨ (∃ k l, k < l ∧ γ = ev k + ev l) := by
  by_cases h0 : γ = 0
  · exact Or.inl h0
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h0
  simp only [Pi.zero_apply] at hk
  have e1 : γ = ev k + (γ - ev k) := by
    funext t
    simp only [Pi.add_apply, Pi.sub_apply, ev_apply]
    by_cases h : t = k
    · subst h; simp only [↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega
  have s1 : ∑ t, (γ - ev k) t ≤ 1 := by
    have := congrArg (fun u : Fin r → ℕ => ∑ t, u t) e1
    simp only [Pi.add_apply, Finset.sum_add_distrib, sum_ev] at this
    omega
  by_cases h1 : γ - ev k = 0
  · right; left; exact ⟨k, by rw [e1, h1, add_zero]⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.mp h1
  simp only [Pi.zero_apply] at hl
  have e2 : γ - ev k = ev l + (γ - ev k - ev l) := by
    funext t
    simp only [Pi.sub_apply, ev_apply] at hl
    simp only [Pi.add_apply, Pi.sub_apply, ev_apply]
    by_cases h : t = l
    · subst h; simp only [↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega
  have s2 : ∑ t, (γ - ev k - ev l) t = 0 := by
    have := congrArg (fun u : Fin r → ℕ => ∑ t, u t) e2
    simp only [Pi.add_apply, Finset.sum_add_distrib, sum_ev] at this
    omega
  have h2 : γ - ev k - ev l = 0 := by
    funext t
    exact (Finset.sum_eq_zero_iff.mp s2) t (Finset.mem_univ t)
  have e : γ = ev k + ev l := by rw [e1, e2, h2, add_zero]
  right; right
  rcases lt_trichotomy k l with h | rfl | h
  · right; exact ⟨k, l, h, e⟩
  · left; exact ⟨k, e⟩
  · right; exact ⟨l, k, h, by rw [e, add_comm]⟩

/-- The products of the decomposition: `a_0 b_0`, `P_i`, `Q_i`, `R_ij` and `S_ij` for `i ≤ j`, and
`T_ij` for `i < j`. -/
abbrev Idx (r : ℕ) : Type :=
  Unit ⊕ (Fin r ⊕ (Fin r ⊕ ((Fin r × Fin r) ⊕ ((Fin r × Fin r) ⊕ (Fin r × Fin r)))))

/-- The indicator of the monomial `w`. -/
def ix (K : Type*) [Field K] {r : ℕ} (w u : Fin r → ℕ) : K := if u = w then 1 else 0

/-- The coefficient of `x^u` in the linear form of each product (the same for both factors). -/
def Acoef (K : Type*) [Field K] {r : ℕ} : Idx r → (Fin r → ℕ) → K :=
  Sum.elim (fun _ u => ix K 0 u) (Sum.elim (fun i u => ix K 0 u + ix K (ev i) u)
    (Sum.elim (fun i u => ix K (ev i) u) (Sum.elim (fun p u => ix K 0 u + ix K (ev p.1 + ev p.2) u)
      (Sum.elim (fun p u => ix K (ev p.1 + ev p.2) u) (fun p u => ix K (ev p.1) u + ix K (ev p.2) u)))))

/-- The coefficient of `x^γ` in the output of each product. -/
def Ocoef (K : Type*) [Field K] {r : ℕ} : Idx r → (Fin r → ℕ) → K :=
  Sum.elim (fun _ γ => if γ = 0 then 1 else -1) (Sum.elim (fun i γ => ix K (ev i) γ)
    (Sum.elim (fun i γ => -ix K (ev i) γ + ix K (ev i + ev i) γ -
        (if γ i = 1 ∧ ∑ t, γ t = 2 then 1 else 0))
      (Sum.elim (fun p γ => ix K (ev p.1 + ev p.2) γ)
        (Sum.elim (fun p γ => -ix K (ev p.1 + ev p.2) γ) (fun p γ => ix K (ev p.1 + ev p.2) γ)))))

/-- The index set of the products. -/
def idxSet (r : ℕ) : Finset (Idx r) :=
  Finset.univ.disjSum (Finset.univ.disjSum (Finset.univ.disjSum
    ((Finset.univ.filter fun p : Fin r × Fin r => p.1 ≤ p.2).disjSum
      ((Finset.univ.filter fun p : Fin r × Fin r => p.1 ≤ p.2).disjSum
        (Finset.univ.filter fun p : Fin r × Fin r => p.1 < p.2)))))

theorem key_sum (K : Type*) [Field K] {r : ℕ} (u v γ : Fin r → ℕ) :
    ∑ t ∈ idxSet r, Acoef K t u * Acoef K t v * Ocoef K t γ =
      ix K 0 u * ix K 0 v * (if γ = 0 then 1 else -1) +
      (∑ i : Fin r, (ix K 0 u + ix K (ev i) u) * (ix K 0 v + ix K (ev i) v) * ix K (ev i) γ +
      (∑ i : Fin r, ix K (ev i) u * ix K (ev i) v * (-ix K (ev i) γ + ix K (ev i + ev i) γ -
        (if γ i = 1 ∧ ∑ t, γ t = 2 then 1 else 0)) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 ≤ p.2),
        (ix K 0 u + ix K (ev p.1 + ev p.2) u) * (ix K 0 v + ix K (ev p.1 + ev p.2) v) *
          ix K (ev p.1 + ev p.2) γ +
      (∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 ≤ p.2),
        ix K (ev p.1 + ev p.2) u * ix K (ev p.1 + ev p.2) v * -ix K (ev p.1 + ev p.2) γ +
      ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
        (ix K (ev p.1) u + ix K (ev p.2) u) * (ix K (ev p.1) v + ix K (ev p.2) v) *
          ix K (ev p.1 + ev p.2) γ)))) := by
  simp only [idxSet, Finset.sum_disjSum, Acoef, Ocoef, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_unique, Finset.sum_singleton]

theorem zero_eq_ev {r : ℕ} (i : Fin r) : ((0 : Fin r → ℕ) = ev i) = False :=
  eq_false fun h => ev_ne_zero i h.symm

theorem zero_eq_ev_add {r : ℕ} (i j : Fin r) : ((0 : Fin r → ℕ) = ev i + ev j) = False :=
  eq_false fun h => ev_add_ne_zero i j h.symm

theorem ev_eq_ev_add {r : ℕ} (k i j : Fin r) : (ev k = ev i + ev j) = False :=
  eq_false fun h => ev_add_ne_ev i j k h.symm

theorem ev_add_eq_ev {r : ℕ} (i j k : Fin r) : (ev i + ev j = ev k) = False :=
  eq_false fun h => ev_add_ne_ev i j k h

theorem ev_eq_ev {r : ℕ} (i j : Fin r) : (ev i = ev j) = (i = j) := propext ev_inj

theorem KM_zero (K : Type*) [Field K] {r : ℕ} (u v : Fin r → ℕ) :
    (if u + v = 0 then 1 else 0 : K) = ∑ t ∈ idxSet r, Acoef K t u * Acoef K t v * Ocoef K t 0 := by
  rw [key_sum, ind_zero]
  simp [ix, zero_eq_ev, zero_eq_ev_add]

theorem KM_ev (K : Type*) [Field K] {r : ℕ} (u v : Fin r → ℕ) (k : Fin r) :
    (if u + v = ev k then 1 else 0 : K) =
      ∑ t ∈ idxSet r, Acoef K t u * Acoef K t v * Ocoef K t (ev k) := by
  rw [key_sum, ind_ev]
  simp only [ix, ev_eq_ev, ev_eq_ev_add, ev_ne_zero, ↓reduceIte, mul_zero, Finset.sum_const_zero,
    add_zero, sum_ev]
  by_cases ha : u = 0 <;> by_cases hb : u = ev k <;> by_cases hc : v = 0 <;>
    by_cases hd : v = ev k <;> simp [ha, hb, hc, hd, zero_eq_ev, ev_ne_zero]

theorem KM_two (K : Type*) [Field K] {r : ℕ} (u v : Fin r → ℕ) (k : Fin r) :
    (if u + v = ev k + ev k then 1 else 0 : K) =
      ∑ t ∈ idxSet r, Acoef K t u * Acoef K t v * Ocoef K t (ev k + ev k) := by
  rw [key_sum, ind_two]
  have hT : ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
      (ix K (ev p.1) u + ix K (ev p.2) u) * (ix K (ev p.1) v + ix K (ev p.2) v) *
        ix K (ev p.1 + ev p.2) (ev k + ev k) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have : ¬ (ev k + ev k = ev p.1 + ev p.2) := by
      rw [ev_add_inj]; omega
    simp [ix, this]
  have hR : ∀ g : Fin r × Fin r → K,
      ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 ≤ p.2),
        g p * ix K (ev p.1 + ev p.2) (ev k + ev k) = g (k, k) := by
    intro g
    rw [Finset.sum_eq_single (k, k)]
    · simp [ix]
    · intro p hp hne
      have : ¬ (ev k + ev k = ev p.1 + ev p.2) := by
        rw [ev_add_inj]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hne (Prod.ext h1.symm h2.symm)
        · exact hne (Prod.ext h2.symm h1.symm)
      simp [ix, this]
    · simp
  have hS : ∀ g : Fin r × Fin r → K,
      ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 ≤ p.2),
        g p * -ix K (ev p.1 + ev p.2) (ev k + ev k) = -g (k, k) := by
    intro g
    rw [← hR g, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hQ : ∀ i : Fin r, (-ix K (ev i) (ev k + ev k) + ix K (ev i + ev i) (ev k + ev k) -
      (if (ev k + ev k) i = 1 ∧ ∑ t, (ev k + ev k) t = 2 then 1 else 0) : K) =
        if k = i then 1 else 0 := by
    intro i
    have h1 : ((ev k + ev k) i = 1) = False := by
      apply eq_false; simp only [Pi.add_apply, ev_apply]; split_ifs <;> omega
    have h2 : (ev k + ev k = ev i + ev i) = (k = i) := by
      apply propext; rw [ev_add_inj]; tauto
    simp only [ix, ev_add_eq_ev, h1, h2, false_and, ↓reduceIte, neg_zero, zero_add, sub_zero]
  rw [hT, hR, hS]
  simp only [hQ]
  simp only [ix, ev_add_eq_ev, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
  by_cases ha : u = 0 <;> by_cases hb : u = ev k <;> by_cases hc : v = 0 <;>
    by_cases hd : v = ev k <;> by_cases he : u = ev k + ev k <;> by_cases hf : v = ev k + ev k <;>
    simp [ha, hb, hc, hd, he, hf, zero_eq_ev, ev_ne_zero, zero_eq_ev_add, ev_add_eq_ev, ev_eq_ev]

theorem ix_def (K : Type*) [Field K] {r : ℕ} (w u : Fin r → ℕ) :
    (if u = w then (1 : K) else 0) = ix K w u := rfl

theorem KM_pair (K : Type*) [Field K] {r : ℕ} (u v : Fin r → ℕ) (k l : Fin r) (hkl : k < l) :
    (if u + v = ev k + ev l then 1 else 0 : K) =
      ∑ t ∈ idxSet r, Acoef K t u * Acoef K t v * Ocoef K t (ev k + ev l) := by
  have hne : k ≠ l := ne_of_lt hkl
  rw [key_sum, ind_pair K u v k l hne]
  simp only [ix_def]
  have hP : ∀ i : Fin r, ix K (ev i) (ev k + ev l) = 0 := fun i => by
    simp [ix, ev_add_eq_ev]
  have hO : (if ev k + ev l = 0 then (1 : K) else -1) = -1 := by simp [ev_ne_zero]
  have hQ : ∀ i : Fin r, (-ix K (ev i) (ev k + ev l) + ix K (ev i + ev i) (ev k + ev l) -
      (if (ev k + ev l) i = 1 ∧ ∑ t, (ev k + ev l) t = 2 then 1 else 0) : K) =
        -((if k = i then 1 else 0) + (if l = i then 1 else 0)) := by
    intro i
    have h2 : (ev k + ev l = ev i + ev i) = False := by
      apply eq_false; rw [ev_add_inj]; omega
    have h3 : ∑ t, (ev k + ev l) t = 2 := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, sum_ev]
    have h4 : (ev k + ev l) i = (if i = k then 1 else 0) + (if i = l then 1 else 0) := by
      simp [ev_apply]
    simp only [ix, ev_add_eq_ev, h2, h3, h4, ↓reduceIte, and_true, neg_zero, zero_add]
    by_cases h5 : i = k
    · subst h5; simp [hne, Ne.symm hne]
    · by_cases h6 : i = l
      · subst h6; simp [h5, Ne.symm h5]
      · simp [h5, h6, Ne.symm h5, Ne.symm h6]
  have hLe : ∀ g : Fin r × Fin r → K,
      ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 ≤ p.2),
        g p * ix K (ev p.1 + ev p.2) (ev k + ev l) = g (k, l) := by
    intro g
    rw [Finset.sum_eq_single (k, l)]
    · simp [ix]
    · intro p hp hne'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have : ¬ (ev k + ev l = ev p.1 + ev p.2) := by
        rw [ev_add_inj]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hne' (Prod.ext h1.symm h2.symm)
        · rw [← h1, ← h2] at hp; exact absurd hp (not_le.mpr hkl)
      simp [ix, this]
    · intro h; simp [le_of_lt hkl] at h
  have hLt : ∀ g : Fin r × Fin r → K,
      ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
        g p * ix K (ev p.1 + ev p.2) (ev k + ev l) = g (k, l) := by
    intro g
    rw [Finset.sum_eq_single (k, l)]
    · simp [ix]
    · intro p hp hne'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have : ¬ (ev k + ev l = ev p.1 + ev p.2) := by
        rw [ev_add_inj]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hne' (Prod.ext h1.symm h2.symm)
        · rw [← h1, ← h2] at hp; exact absurd hp (lt_asymm hkl)
      simp [ix, this]
    · intro h; simp [hkl] at h
  have hS : ∀ g : Fin r × Fin r → K,
      ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 ≤ p.2),
        g p * -ix K (ev p.1 + ev p.2) (ev k + ev l) = -g (k, l) := by
    intro g
    rw [← hLe g, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hLe, hS, hLt, hO]
  simp only [hQ]
  simp only [hP, mul_zero, Finset.sum_const_zero, zero_add]
  simp only [mul_neg, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    Finset.sum_mul_boole, Finset.mem_univ, ↓reduceIte]
  ring

theorem KM (K : Type*) [Field K] {r : ℕ} (u v γ : Fin r → ℕ) (hγ : ∑ t, γ t ≤ 2) :
    (if u + v = γ then 1 else 0 : K) = ∑ t ∈ idxSet r, Acoef K t u * Acoef K t v * Ocoef K t γ := by
  rcases shape γ hγ with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, l, hkl, rfl⟩
  · exact KM_zero K u v
  · exact KM_ev K u v k
  · exact KM_two K u v k
  · exact KM_pair K u v k l hkl

theorem sum_sub_id (n : ℕ) (c : ℚ) :
    ∑ i ∈ Finset.range n, (c - (i : ℚ)) = n * c - n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem card_le_pairs (r : ℕ) :
    (((Finset.univ.filter fun p : Fin r × Fin r => p.1 ≤ p.2).card : ℕ) : ℚ) =
      (r : ℚ) * ((r : ℚ) + 1) / 2 := by
  rw [Finset.natCast_card_filter, Fintype.sum_prod_type]
  have h1 : ∀ i : Fin r, (∑ j : Fin r, if i ≤ j then (1 : ℚ) else 0) = (r : ℚ) - (i : ℕ) := by
    intro i
    have e : (∑ j : Fin r, if i ≤ j then (1 : ℚ) else 0) =
        ∑ j : Fin r, if (i : ℕ) ≤ (j : ℕ) then (1 : ℚ) else 0 :=
      Finset.sum_congr rfl fun j _ => by simp only [Fin.le_def]
    rw [e, Fin.sum_univ_eq_sum_range (fun j => if (i : ℕ) ≤ j then (1 : ℚ) else 0) r]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      show (Finset.range r).filter (fun j => (i : ℕ) ≤ j) = Finset.Ico (i : ℕ) r by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
      Nat.card_Ico, Nat.cast_sub i.isLt.le]
  rw [Finset.sum_congr rfl fun i _ => h1 i,
    Fin.sum_univ_eq_sum_range (fun i => (r : ℚ) - (i : ℚ)) r, sum_sub_id]
  ring

theorem card_lt_pairs (r : ℕ) :
    (((Finset.univ.filter fun p : Fin r × Fin r => p.1 < p.2).card : ℕ) : ℚ) =
      (r : ℚ) * ((r : ℚ) - 1) / 2 := by
  rw [Finset.natCast_card_filter, Fintype.sum_prod_type]
  have h1 : ∀ i : Fin r, (∑ j : Fin r, if i < j then (1 : ℚ) else 0) = (r : ℚ) - (i : ℕ) - 1 := by
    intro i
    have e : (∑ j : Fin r, if i < j then (1 : ℚ) else 0) =
        ∑ j : Fin r, if (i : ℕ) < (j : ℕ) then (1 : ℚ) else 0 :=
      Finset.sum_congr rfl fun j _ => by simp only [Fin.lt_def]
    rw [e, Fin.sum_univ_eq_sum_range (fun j => if (i : ℕ) < j then (1 : ℚ) else 0) r]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      show (Finset.range r).filter (fun j => (i : ℕ) < j) = Finset.Ioo (i : ℕ) r by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]; omega,
      Nat.card_Ioo]
    have := i.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  rw [Fin.sum_univ_eq_sum_range (fun i => (r : ℚ) - (i : ℚ) - 1) r]
  simp only [sub_sub]
  rw [Finset.sum_congr rfl fun (i : ℕ) _ => show (r : ℚ) - ((i : ℚ) + 1) = ((r : ℚ) - 1) - (i : ℚ) by
    ring]
  rw [sum_sub_id]
  ring

theorem card_idxSet (r : ℕ) : ((idxSet r).card : ℚ) = 1 + r + 3 * r * (r + 1) / 2 := by
  simp only [idxSet, Finset.card_disjSum, Finset.card_univ, Fintype.card_unit, Fintype.card_fin]
  push_cast
  rw [card_le_pairs, card_lt_pairs]
  ring

/-- The linear form of a product, the same for both factors. -/
noncomputable def lin (r : ℕ) (K : Type*) [Field K] (t : Idx r) :
    TotalDegreeTruncatedPolynomialAlgebras r 2 K →ₗ[K] K :=
  ∑ a : Fin (totalDegreeMonomials r 2).length,
    Acoef K t (totalDegreeMonomials r 2)[a] • StructAlg.basis.coord a

theorem lin_apply (r : ℕ) (K : Type*) [Field K] (t : Idx r)
    (x : TotalDegreeTruncatedPolynomialAlgebras r 2 K) :
    lin r K t x = ∑ a : Fin (totalDegreeMonomials r 2).length,
      Acoef K t (totalDegreeMonomials r 2)[a] * x a := by
  simp [lin, Module.Basis.coord_apply]

/-- The output vector of a product. -/
noncomputable def outv (r : ℕ) (K : Type*) [Field K] (t : Idx r) :
    TotalDegreeTruncatedPolynomialAlgebras r 2 K :=
  fun c => Ocoef K t (totalDegreeMonomials r 2)[c]

theorem sum_apply' (r : ℕ) (K : Type*) [Field K] {ι : Type*} (s : Finset ι)
    (f : ι → TotalDegreeTruncatedPolynomialAlgebras r 2 K)
    (o : Fin (totalDegreeMonomials r 2).length) : (∑ t ∈ s, f t) o = ∑ t ∈ s, f t o := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, StructAlg.add_apply, ih]

theorem product_eq (r : ℕ) (K : Type*) [Field K] (x y : TotalDegreeTruncatedPolynomialAlgebras r 2 K) :
    totalDegreeTruncatedPolynomialMultiplication r 2 K x y =
      ∑ t ∈ idxSet r, (lin r K t x * lin r K t y) • outv r K t := by
  apply StructAlg.ext
  intro c
  rw [totalDegreeTruncatedPolynomialMultiplication, LinearMap.mul_apply', StructAlg.mul_apply,
    sum_apply']
  simp only [StructAlg.smul_apply, lin_apply, outv]
  have hT : ∀ i j : Fin (totalDegreeMonomials r 2).length,
      TotalDegreeTruncatedPolynomialAlgebras.tensor r 2 K i j c =
        ∑ t ∈ idxSet r, Acoef K t (totalDegreeMonomials r 2)[i] *
          Acoef K t (totalDegreeMonomials r 2)[j] * Ocoef K t (totalDegreeMonomials r 2)[c] := by
    intro i j
    rw [TotalDegreeTruncatedPolynomialAlgebras.tensor_eq]
    exact KM K _ _ _ (TotalDegreeTruncatedPolynomialAlgebras.sum_monomial_le c)
  calc ∑ i : Fin (totalDegreeMonomials r 2).length, ∑ j : Fin (totalDegreeMonomials r 2).length,
        TotalDegreeTruncatedPolynomialAlgebras.tensor r 2 K i j c * x i * y j
      = ∑ i : Fin (totalDegreeMonomials r 2).length, ∑ j : Fin (totalDegreeMonomials r 2).length,
          ∑ t ∈ idxSet r, Acoef K t (totalDegreeMonomials r 2)[i] *
            Acoef K t (totalDegreeMonomials r 2)[j] * Ocoef K t (totalDegreeMonomials r 2)[c] *
              x i * y j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hT, Finset.sum_mul, Finset.sum_mul]
    _ = ∑ i : Fin (totalDegreeMonomials r 2).length, ∑ t ∈ idxSet r,
          ∑ j : Fin (totalDegreeMonomials r 2).length, Acoef K t (totalDegreeMonomials r 2)[i] *
            Acoef K t (totalDegreeMonomials r 2)[j] * Ocoef K t (totalDegreeMonomials r 2)[c] *
              x i * y j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ t ∈ idxSet r, ∑ i : Fin (totalDegreeMonomials r 2).length,
          ∑ j : Fin (totalDegreeMonomials r 2).length, Acoef K t (totalDegreeMonomials r 2)[i] *
            Acoef K t (totalDegreeMonomials r 2)[j] * Ocoef K t (totalDegreeMonomials r 2)[c] *
              x i * y j :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

theorem rank_le (r : ℕ) (K : Type*) [Field K] :
    bilinearRank (totalDegreeTruncatedPolynomialMultiplication r 2 K) ≤ (idxSet r).card :=
  bilinearRank_le_card_of_eq_sum (idxSet r) (lin r K) (lin r K) (outv r K) (product_eq r K)

theorem main (r : ℕ) (h_r : 2 ≤ r) :
    ((OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.totalDegreeTruncatedPolynomialMultiplication r 2 ℂ)) : ℕ) : ℚ) ≤ (((1 : ℚ) + (r : ℚ)) + ((((3 : ℚ) * (r : ℚ)) * ((r : ℚ) + (1 : ℚ))) / (2 : ℚ))) := by
  have _ := h_r
  have h := (quadraticComplexity_bilinearPolynomials_le_bilinearRank
    (totalDegreeTruncatedPolynomialMultiplication r 2 ℂ)).trans (rank_le r ℂ)
  calc _ ≤ ((idxSet r).card : ℚ) := by exact_mod_cast h
    _ = _ := by rw [card_idxSet]

end TotalDegreeTruncatedPolynomialAlgebras.R003758