import Catalogue.TotalDegreeTruncatedPolynomialAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.MoreInstances
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import OpenTanuki.Algebra.QuadraticAlderStrassen
import OpenTanuki.Bilinear.Quantities
import Catalogue.Properties.TotalDegreeTruncatedPolynomialAlgebras
import OpenTanuki.Bilinear.NaiveBounds
import Catalogue.RankHelpers.TotalDegreeTruncatedPolynomialAlgebras
import OpenTanuki.Bilinear.Substitution
import OpenTanuki.Bilinear.UniformSubstitution

/-! The rank of multiplication in `F[x_1, …, x_r]/𝔪^3` is `1 + r + 3r(r+1)/2`. The upper bound is
an explicit decomposition. For the lower bound, substitute away the `r(r+1)/2` monomials of degree
two in the first factor and then in the second: each substitution removes as many products, and
the remaining products still give every monomial, which needs `1 + r + r(r+1)/2` more. -/
namespace TotalDegreeTruncatedPolynomialAlgebras.R003755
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

section Generic2
open Finset Module

variable {F : Type*} [Field F]
variable {M N P : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  [AddCommGroup P] [Module F P] [Module.Finite F M] [Module.Finite F N] [Module.Finite F P]

/-- Substitution in the first argument: if `f` is concise on the image of `ι`, then some linear
correction `p` into the domain of `ι` removes `dim V` terms. -/
theorem subst_first (f : M →ₗ[F] N →ₗ[F] P) {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] (ι : V →ₗ[F] M) (hι : ∀ v, f (ι v) = 0 → v = 0) :
    ∃ p : M →ₗ[F] V,
      bilinearRank (f ∘ₗ (LinearMap.id - ι ∘ₗ p)) + finrank F V ≤ bilinearRank f := by
  classical
  obtain ⟨a, b, c, h⟩ := exists_bilinearRank_sum f
  have hker : ∀ v, (∀ i ∈ (univ : Finset (Fin (bilinearRank f))), (a i ∘ₗ ι) v = 0) →
      v = 0 := by
    intro v hv
    apply hι
    ext y
    rw [h, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [show (a i) (ι v) = 0 from hv i (mem_univ i), zero_mul, zero_smul]
  obtain ⟨s, -, hcard, e, he⟩ := exists_eval_basis_in univ (fun i => a i ∘ₗ ι) hker
  let p : M →ₗ[F] V := e.symm.toLinearMap ∘ₗ LinearMap.pi (fun i : s => a i)
  have hp : ∀ x, ∀ i ∈ s, a i (x - ι (p x)) = 0 := by
    intro x i hi
    have h1 := he (p x) ⟨i, hi⟩
    simp only [p, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearMap.pi_apply] at h1
    rw [map_sub, sub_eq_zero]
    exact h1
  have hsum : ∀ x y, (f ∘ₗ (LinearMap.id - ι ∘ₗ p)) x y =
      ∑ i ∈ univ \ s, ((a i ∘ₗ (LinearMap.id - ι ∘ₗ p)) x * b i y) • c i := by
    intro x y
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [h, ← Finset.sum_sdiff (subset_univ s)]
    rw [Finset.sum_eq_zero (s := s) (fun i hi => by rw [hp x i hi, zero_mul, zero_smul]),
      add_zero]
  have hle := bilinearRank_le_of_sum (univ \ s) _ b c hsum
  have hs : s.card ≤ bilinearRank f := (card_le_univ s).trans (by simp)
  rw [card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin] at hle
  exact ⟨p, by omega⟩

/-- Substitution in the second argument. -/
theorem subst_second (f : M →ₗ[F] N →ₗ[F] P) {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] (ι : V →ₗ[F] N) (hι : ∀ v, f.flip (ι v) = 0 → v = 0) :
    ∃ q : N →ₗ[F] V,
      bilinearRank (f.compl₂ (LinearMap.id - ι ∘ₗ q)) + finrank F V ≤ bilinearRank f := by
  obtain ⟨q, hq⟩ := subst_first f.flip ι hι
  refine ⟨q, ?_⟩
  have e : (f.flip ∘ₗ (LinearMap.id - ι ∘ₗ q)).flip = f.compl₂ (LinearMap.id - ι ∘ₗ q) := by
    ext x y
    rfl
  rw [← e, bilinearRank_flip, ← bilinearRank_flip f]
  exact hq
end Generic2

/-- A product of two basis vectors of `StructAlg R T` whose structure constants vanish except at
`k₀`. -/
theorem structAlg_basis_mul {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    (i j k0 : Fin d) (s : R) (h : ∀ k, T i j k = if k = k0 then s else 0) :
    (Catalogue.StructAlg.basis i : Catalogue.StructAlg R T) * Catalogue.StructAlg.basis j =
      s • Catalogue.StructAlg.basis k0 := by
  have hb : ∀ i k : Fin d, (Catalogue.StructAlg.basis i : Catalogue.StructAlg R T) k =
      if k = i then 1 else 0 := fun i k => by
    have := Catalogue.StructAlg.basis_repr (T := T) (Catalogue.StructAlg.basis i) k
    rw [Module.Basis.repr_self, Finsupp.single_apply] at this
    exact this.symm.trans (if_congr eq_comm rfl rfl)
  refine Catalogue.StructAlg.ext fun k => ?_
  rw [Catalogue.StructAlg.mul_apply, Catalogue.StructAlg.smul_apply]
  simp [hb, h]

section Truncated

open Catalogue TotalDegreeTruncatedPolynomialAlgebras Module

variable {r : ℕ} {K : Type*} [Field K]

/-- The degree of the basis monomial with index `a`. -/
def tdeg {d : ℕ} (a : Fin (totalDegreeMonomials r d).length) : ℕ :=
  ∑ l, (totalDegreeMonomials r d)[a] l

theorem tdm_append (r b e : ℕ) : totalDegreeMonomials r (b + e) =
    totalDegreeMonomials r b ++ ((List.range e).map ((b + 1) + ·)).flatMap (vecsOfSum r) := by
  unfold totalDegreeMonomials
  rw [show b + e + 1 = (b + 1) + e by omega, List.range_add, List.flatMap_append]

theorem tdm_length_le {b d : ℕ} (hbd : b ≤ d) :
    (totalDegreeMonomials r b).length ≤ (totalDegreeMonomials r d).length := by
  obtain ⟨e, rfl⟩ : ∃ e, d = b + e := ⟨d - b, by omega⟩
  rw [tdm_append r b e, List.length_append]
  omega

theorem tdeg_le {d : ℕ} (a : Fin (totalDegreeMonomials r d).length) : tdeg a ≤ d :=
  sum_monomial_le a

/-- The monomials after the first `|{α : |α| ≤ b}|` have degree above `b`. -/
theorem tdeg_high {d b : ℕ} (hbd : b ≤ d) (i : Fin (totalDegreeMonomials r d).length)
    (hi : (totalDegreeMonomials r b).length ≤ i) : b < tdeg i := by
  obtain ⟨e, rfl⟩ : ∃ e, d = b + e := ⟨d - b, by omega⟩
  have h := tdm_append r b e
  have hmem : (totalDegreeMonomials r (b + e))[(i : ℕ)] ∈
      ((List.range e).map ((b + 1) + ·)).flatMap (vecsOfSum r) := by
    rw [List.getElem_of_eq h i.isLt, List.getElem_append_right hi]
    exact List.getElem_mem _
  obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp hmem
  obtain ⟨t', -, rfl⟩ := List.mem_map.mp ht
  have := mem_vecsOfSum.mp hu
  unfold tdeg
  rw [Fin.getElem_fin]
  omega

theorem tb_apply {d : ℕ} (j k : Fin (totalDegreeMonomials r d).length) :
    (StructAlg.basis j : TotalDegreeTruncatedPolynomialAlgebras r d K) k = if k = j then 1 else 0 := by
  have := StructAlg.basis_repr (T := TotalDegreeTruncatedPolynomialAlgebras.tensor r d K)
    (StructAlg.basis j) k
  rw [Module.Basis.repr_self, Finsupp.single_apply] at this
  exact this.symm.trans (if_congr eq_comm rfl rfl)

/-- The elements whose coordinates vanish at every monomial of degree below `s`. -/
def HiS {d : ℕ} (s : ℕ) : Submodule K (TotalDegreeTruncatedPolynomialAlgebras r d K) where
  carrier := {x | ∀ k, tdeg k < s → x k = 0}
  add_mem' := fun {x y} hx hy k hk => by rw [StructAlg.add_apply, hx k hk, hy k hk, add_zero]
  zero_mem' := fun k _ => StructAlg.zero_apply k
  smul_mem' := fun c x hx k hk => by rw [StructAlg.smul_apply, hx k hk, mul_zero]

/-- Membership in `HiS s`. -/
def Hi {d : ℕ} (s : ℕ) (x : TotalDegreeTruncatedPolynomialAlgebras r d K) : Prop :=
  x ∈ HiS (K := K) s

theorem hi_mul {d s s' : ℕ} {x y : TotalDegreeTruncatedPolynomialAlgebras r d K} (hx : Hi s x)
    (hy : Hi s' y) : Hi (s + s') (x * y) := by
  show ∀ k, tdeg k < s + s' → (x * y) k = 0
  intro k hk
  rw [StructAlg.mul_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hi : tdeg i < s
  · rw [show x i = 0 from hx i hi]; ring
  by_cases hj : tdeg j < s'
  · rw [show y j = 0 from hy j hj]; ring
  rw [tensor_eq]
  split_ifs with h
  · exfalso
    have : tdeg k = tdeg i + tdeg j := by
      show ∑ l, (totalDegreeMonomials r d)[k] l = ∑ l, (totalDegreeMonomials r d)[i] l +
        ∑ l, (totalDegreeMonomials r d)[j] l
      rw [← h]
      simp [Finset.sum_add_distrib]
    omega
  · ring

theorem hi_basis {d : ℕ} (i : Fin (totalDegreeMonomials r d).length) :
    Hi (tdeg i) (StructAlg.basis i : TotalDegreeTruncatedPolynomialAlgebras r d K) := by
  show ∀ k, tdeg k < tdeg i → _
  intro k hk
  rw [tb_apply]
  have : k ≠ i := fun e => by subst e; omega
  simp [this]

theorem hi_mono {d s s' : ℕ} {x : TotalDegreeTruncatedPolynomialAlgebras r d K} (h : Hi s x)
    (hs : s' ≤ s) : Hi s' x := fun k hk => h k (by omega)

theorem hi_zero_of_gt {d s : ℕ} {x : TotalDegreeTruncatedPolynomialAlgebras r d K} (h : Hi s x)
    (hs : d < s) : x = 0 :=
  StructAlg.ext fun k => by
    rw [show x k = 0 from h k (by have := tdeg_le k; omega), StructAlg.zero_apply]

theorem hi_mem {d s : ℕ} {x : TotalDegreeTruncatedPolynomialAlgebras r d K}
    {S : Submodule K (TotalDegreeTruncatedPolynomialAlgebras r d K)} (h : Hi s x)
    (hS : ∀ k, s ≤ tdeg k → StructAlg.basis k ∈ S) : x ∈ S := by
  rw [← (StructAlg.basis : Basis _ K (TotalDegreeTruncatedPolynomialAlgebras r d K)).sum_repr x]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : tdeg k < s
  · rw [StructAlg.basis_repr, show x k = 0 from h k hk, zero_smul]; exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hS k (by omega))

theorem unit_mul_right {d : ℕ} (z : Fin (totalDegreeMonomials r d).length)
    (hz : (totalDegreeMonomials r d)[z] = 0) (x : TotalDegreeTruncatedPolynomialAlgebras r d K) :
    x * StructAlg.basis z = x := by
  refine StructAlg.ext fun k => ?_
  rw [StructAlg.mul_apply]
  simp only [tb_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    tensor_eq, hz, add_zero]
  rw [Finset.sum_eq_single k (fun i _ hi => by
    split_ifs with hc
    · exact absurd (monomial_injective r d hc) hi
    · simp) (by simp)]
  simp

theorem unit_mul_left {d : ℕ} (z : Fin (totalDegreeMonomials r d).length)
    (hz : (totalDegreeMonomials r d)[z] = 0) (x : TotalDegreeTruncatedPolynomialAlgebras r d K) :
    StructAlg.basis z * x = x := by
  refine StructAlg.ext fun k => ?_
  rw [StructAlg.mul_apply, Finset.sum_comm]
  simp only [tb_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, tensor_eq, hz, zero_add]
  rw [Finset.sum_eq_single k (fun i _ hi => by
    split_ifs with hc
    · exact absurd (monomial_injective r d hc) hi
    · simp) (by simp)]
  simp

theorem exists_split (m : Fin r → ℕ) (s : ℕ) (hs : s ≤ ∑ l, m l) :
    ∃ m1 : Fin r → ℕ, m1 ≤ m ∧ ∑ l, m1 l = s := by
  induction s with
  | zero => exact ⟨0, fun _ => Nat.zero_le _, by simp⟩
  | succ s ih =>
    obtain ⟨m1, hle, hsum⟩ := ih (by omega)
    have hex : ∃ l, m1 l < m l := by
      by_contra hc
      have h1 : ∀ l, m l ≤ m1 l := fun l => not_lt.mp (fun h => hc ⟨l, h⟩)
      have : ∑ l, m l ≤ ∑ l, m1 l := Finset.sum_le_sum fun l _ => h1 l
      omega
    obtain ⟨l, hl⟩ := hex
    refine ⟨m1 + Pi.single l 1, fun l' => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.single_apply]
      split_ifs with h
      · subst h; omega
      · simpa using hle l'
    · simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, hsum]
      simp [Finset.sum_pi_single']

/-- If for all monomials `x^α`, `x^β` some `(x^α - X)(x^β - Y)` with `X` of degree above `b` and
`Y` of degree above `a` lies in `S`, then `S` is everything: by downward induction on the degree,
every monomial `x^γ` is `x^α x^β` with `|α| = min(|γ|, b)`, up to terms of higher degree. -/
theorem span_top (a b : ℕ) {K : Type*} [Field K]
    (S : Submodule K (TotalDegreeTruncatedPolynomialAlgebras r (b + a) K))
    (hS : ∀ i j : Fin (totalDegreeMonomials r (b + a)).length, ∃ X Y, Hi (b + 1) X ∧
      Hi (a + 1) Y ∧ (StructAlg.basis i - X) * (StructAlg.basis j - Y) ∈ S) : S = ⊤ := by
  classical
  let e : Fin (totalDegreeMonomials r (b + a)).length → TotalDegreeTruncatedPolynomialAlgebras r (b + a) K :=
    fun i => StructAlg.basis i
  have key : ∀ n, ∀ c : Fin (totalDegreeMonomials r (b + a)).length, b + a + 1 - n ≤ tdeg c →
      e c ∈ S := by
    intro n
    induction n with
    | zero => intro c hc; exfalso; have := tdeg_le c; omega
    | succ n ih =>
      intro c hc
      by_cases hc' : b + a + 1 - n ≤ tdeg c
      · exact ih c hc'
      have hn : n ≤ b + a := by omega
      have ht : tdeg c = b + a - n := by omega
      set t := tdeg c with htdef
      have hct : ∑ l, (totalDegreeMonomials r (b + a))[c] l = t := by rw [htdef]; rfl
      obtain ⟨m1, hm1, hs1⟩ := exists_split (totalDegreeMonomials r (b + a))[c] (min t b) (by
        rw [hct]; exact min_le_left _ _)
      have hsum2 : ∑ l, ((totalDegreeMonomials r (b + a))[c] - m1) l = t - min t b := by
        have : ∑ l, ((totalDegreeMonomials r (b + a))[c] - m1) l + ∑ l, m1 l =
            ∑ l, (totalDegreeMonomials r (b + a))[c] l := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ => by
            simp only [Pi.sub_apply]
            have : m1 l ≤ (totalDegreeMonomials r (b + a))[c] l := hm1 l
            omega
        omega
      obtain ⟨i, hi⟩ := exists_monomial (r := r) (d := b + a) (u := m1) (by
        rw [hs1]; have := tdeg_le c; omega)
      obtain ⟨j, hj⟩ := exists_monomial (r := r) (d := b + a)
        (u := (totalDegreeMonomials r (b + a))[c] - m1) (by rw [hsum2]; have := tdeg_le c; omega)
      have hdi : tdeg i = min t b := by
        show ∑ l, (totalDegreeMonomials r (b + a))[i] l = _
        rw [hi, hs1]
      have hdj : tdeg j = t - min t b := by
        show ∑ l, (totalDegreeMonomials r (b + a))[j] l = _
        rw [hj, hsum2]
      have hprod : e i * e j = e c := by
        have hT : ∀ k, TotalDegreeTruncatedPolynomialAlgebras.tensor r (b + a) K i j k =
            if k = c then 1 else 0 := fun k => by
          rw [tensor_eq]
          have : ((totalDegreeMonomials r (b + a))[i] + (totalDegreeMonomials r (b + a))[j] =
              (totalDegreeMonomials r (b + a))[k]) ↔ k = c := by
            rw [hi, hj]
            constructor
            · intro hk
              apply monomial_injective r (b + a)
              show (totalDegreeMonomials r (b + a))[k] = (totalDegreeMonomials r (b + a))[c]
              rw [← hk]
              funext l
              simp only [Pi.add_apply, Pi.sub_apply]
              have : m1 l ≤ (totalDegreeMonomials r (b + a))[c] l := hm1 l
              omega
            · intro hk
              rw [hk]
              funext l
              simp only [Pi.add_apply, Pi.sub_apply]
              have : m1 l ≤ (totalDegreeMonomials r (b + a))[c] l := hm1 l
              omega
          exact if_congr this rfl rfl
        have h1 := structAlg_basis_mul (T := TotalDegreeTruncatedPolynomialAlgebras.tensor r (b + a) K)
          i j c 1 hT
        rw [one_smul] at h1
        exact h1
      obtain ⟨X, Y, hX, hY, hXY⟩ := hS i j
      change (e i - X) * (e j - Y) ∈ S at hXY
      have hrest : Hi (t + 1) ((e i - X) * (e j - Y) - e c) := by
        rw [sub_mul, mul_sub, mul_sub, hprod]
        have h1 : Hi (t + 1) (e i * Y) :=
          hi_mono (hi_mul (hi_basis i) hY) (by rw [hdi]; omega)
        have h2 : Hi (t + 1) (X * e j) :=
          hi_mono (hi_mul hX (hi_basis j)) (by rw [hdj]; omega)
        have h3 : Hi (t + 1) (X * Y) :=
          hi_mono (hi_mul hX hY) (by omega)
        have : e c - e i * Y - (X * e j - X * Y) -
            e c = -(e i * Y) - X * e j + X * Y := by
          abel
        rw [this]
        exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.neg_mem _ h1) h2) h3
      have hmem : (e i - X) * (e j - Y) - e c ∈ S := hi_mem hrest (fun k hk => ih k (by omega))
      have := S.sub_mem hXY hmem
      simpa using this
  rw [eq_top_iff]
  intro x _
  rw [← (StructAlg.basis : Basis _ K (TotalDegreeTruncatedPolynomialAlgebras r (b + a) K)).sum_repr x]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (key (b + a + 1) c (by omega))

/-- The substitution bound: kill the monomials of degree above `b` in the first factor and above
`a` in the second; the remaining products still give every monomial of degree at most `a + b`. -/
theorem trunc_lower' (r a b : ℕ) (K : Type*) [Field K] :
    ((totalDegreeMonomials r (b + a)).length - (totalDegreeMonomials r b).length) +
    ((totalDegreeMonomials r (b + a)).length - (totalDegreeMonomials r a).length) +
    (totalDegreeMonomials r (b + a)).length ≤
      bilinearRank (totalDegreeTruncatedPolynomialMultiplication r (b + a) K) := by
  classical
  have hLb : (totalDegreeMonomials r b).length ≤ (totalDegreeMonomials r (b + a)).length :=
    tdm_length_le (by omega)
  have hLa : (totalDegreeMonomials r a).length ≤ (totalDegreeMonomials r (b + a)).length :=
    tdm_length_le (by omega)
  set L := (totalDegreeMonomials r (b + a)).length with hL
  set Lb := (totalDegreeMonomials r b).length with hLbdef
  set La := (totalDegreeMonomials r a).length with hLadef
  let f := totalDegreeTruncatedPolynomialMultiplication r (b + a) K
  let e : Fin L → TotalDegreeTruncatedPolynomialAlgebras r (b + a) K := fun i => StructAlg.basis i
  have he : ∀ i k, e i k = if k = i then 1 else 0 := fun i k => tb_apply i k
  obtain ⟨z, hz⟩ := exists_monomial (r := r) (d := b + a) (u := 0) (by simp)
  let ιx : (Fin (L - Lb) → K) →ₗ[K] TotalDegreeTruncatedPolynomialAlgebras r (b + a) K :=
    Fintype.linearCombination K (fun j => e ⟨Lb + j, by omega⟩)
  let ιy : (Fin (L - La) → K) →ₗ[K] TotalDegreeTruncatedPolynomialAlgebras r (b + a) K :=
    Fintype.linearCombination K (fun j => e ⟨La + j, by omega⟩)
  have hli : ∀ (n M : ℕ) (hM : M + n ≤ L),
      LinearIndependent K (fun j : Fin n => e ⟨M + j, by omega⟩) := fun n M hM =>
    (StructAlg.basis : Basis _ K (TotalDegreeTruncatedPolynomialAlgebras r (b + a) K)).linearIndependent.comp
      (fun j : Fin n => (⟨M + j, by omega⟩ : Fin L)) (fun j j' h => by
        have := congrArg Fin.val h
        simp only at this
        exact Fin.ext (by omega))
  have hix : ∀ v, Hi (b + 1) (ιx v) := fun v => by
    simp only [ιx, Fintype.linearCombination_apply, Hi]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact hi_mono (hi_basis _) (tdeg_high (by omega) _ (by simp only; omega))
  have hiy : ∀ w, Hi (a + 1) (ιy w) := fun w => by
    simp only [ιy, Fintype.linearCombination_apply, Hi]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact hi_mono (hi_basis _) (tdeg_high (by omega) _ (by simp only; omega))
  have hιx : ∀ v, f (ιx v) = 0 → v = 0 := by
    intro v hv
    have h1 : ιx v = 0 := by
      have := congrArg (fun φ => φ (e z)) hv
      simpa [f, totalDegreeTruncatedPolynomialMultiplication, LinearMap.mul_apply', e,
        unit_mul_right z hz] using this
    funext j
    exact (Fintype.linearIndependent_iff.mp (hli _ Lb (by omega))) v h1 j
  obtain ⟨p, hp⟩ := TotalDegreeTruncatedPolynomialAlgebras.R003755.subst_first f ιx hιx
  let g := f ∘ₗ (LinearMap.id - ιx ∘ₗ p)
  have hg : ∀ x y, g x y = (x - ιx (p x)) * y := fun x y => rfl
  have hιy : ∀ w, g.flip (ιy w) = 0 → w = 0 := by
    intro w hw
    have h1 : ιy w = 0 := by
      have := congrArg (fun φ => φ (e z)) hw
      simp only [LinearMap.flip_apply, hg, sub_mul, LinearMap.zero_apply] at this
      have h0 : ιx (p (e z)) * ιy w = 0 := hi_zero_of_gt (hi_mul (hix _) (hiy _)) (by omega)
      rwa [h0, sub_zero, unit_mul_left z hz] at this
    funext j
    exact (Fintype.linearIndependent_iff.mp (hli _ La (by omega))) w h1 j
  obtain ⟨q, hq⟩ := TotalDegreeTruncatedPolynomialAlgebras.R003755.subst_second g ιy hιy
  let h := g.compl₂ (LinearMap.id - ιy ∘ₗ q)
  let S := Submodule.span K (Set.range fun xy : TotalDegreeTruncatedPolynomialAlgebras r (b + a) K ×
    TotalDegreeTruncatedPolynomialAlgebras r (b + a) K => h xy.1 xy.2)
  have hall : S = ⊤ := span_top a b S fun i j =>
    ⟨ιx (p (e i)), ιy (q (e j)), hix _, hiy _, Submodule.subset_span ⟨(e i, e j), rfl⟩⟩
  have hrk := finrank_span_values_le_bilinearRank h
  have hS : Submodule.span K (Set.range fun xy : TotalDegreeTruncatedPolynomialAlgebras r (b + a) K ×
      TotalDegreeTruncatedPolynomialAlgebras r (b + a) K => h xy.1 xy.2) = ⊤ := hall
  rw [hS, finrank_top, Module.finrank_eq_card_basis
    (StructAlg.basis : Basis _ K (TotalDegreeTruncatedPolynomialAlgebras r (b + a) K)),
    Fintype.card_fin] at hrk
  rw [Module.finrank_fin_fun] at hp hq
  have e1 : bilinearRank g = bilinearRank (f ∘ₗ (LinearMap.id - ιx ∘ₗ p)) := rfl
  have e2 : bilinearRank h = bilinearRank (g.compl₂ (LinearMap.id - ιy ∘ₗ q)) := rfl
  have e3 : bilinearRank f =
      bilinearRank (totalDegreeTruncatedPolynomialMultiplication r (b + a) K) := rfl
  omega

theorem trunc_lower (r a b d : ℕ) (hd : b + a = d) (K : Type*) [Field K] :
    ((totalDegreeMonomials r d).length - (totalDegreeMonomials r b).length) +
    ((totalDegreeMonomials r d).length - (totalDegreeMonomials r a).length) +
    (totalDegreeMonomials r d).length ≤
      bilinearRank (totalDegreeTruncatedPolynomialMultiplication r d K) := by
  subst hd
  exact trunc_lower' r a b K

/-- The same bound for quadratic algorithms. Kill products on a subspace `L` with
`L ⊕ (X_high × Y_high)` everything; every surviving product vanishes on `L ∩ (X_high × Y_high)`,
which the polar identity and the unit force to be `0`. The surviving products span the polar values
`(x^α - X)(x^β - Y)` of points of `L`, which give everything. -/
theorem quad_trunc_lower' (r a b : ℕ) (K : Type*) [Field K] (ℓ : ℕ)
    (hq : QuadraticAlgorithmWithin (totalDegreeTruncatedPolynomialMultiplication r (b + a) K) ℓ) :
    ((totalDegreeMonomials r (b + a)).length - (totalDegreeMonomials r b).length) +
    ((totalDegreeMonomials r (b + a)).length - (totalDegreeMonomials r a).length) +
    (totalDegreeMonomials r (b + a)).length ≤ ℓ := by
  classical
  have hLb : (totalDegreeMonomials r b).length ≤ (totalDegreeMonomials r (b + a)).length :=
    tdm_length_le (by omega)
  have hLa : (totalDegreeMonomials r a).length ≤ (totalDegreeMonomials r (b + a)).length :=
    tdm_length_le (by omega)
  set L := (totalDegreeMonomials r (b + a)).length with hL
  set Lb := (totalDegreeMonomials r b).length with hLbdef
  set La := (totalDegreeMonomials r a).length with hLadef
  let A := TotalDegreeTruncatedPolynomialAlgebras r (b + a) K
  let e : Fin L → A := fun i => StructAlg.basis i
  obtain ⟨z, hz⟩ := exists_monomial (r := r) (d := b + a) (u := 0) (by simp)
  let ιx : (Fin (L - Lb) → K) →ₗ[K] A := Fintype.linearCombination K (fun j => e ⟨Lb + j, by omega⟩)
  let ιy : (Fin (L - La) → K) →ₗ[K] A := Fintype.linearCombination K (fun j => e ⟨La + j, by omega⟩)
  have hli : ∀ (n M : ℕ) (hM : M + n ≤ L),
      LinearIndependent K (fun j : Fin n => e ⟨M + j, by omega⟩) := fun n M hM =>
    (StructAlg.basis : Basis _ K A).linearIndependent.comp
      (fun j : Fin n => (⟨M + j, by omega⟩ : Fin L)) (fun j j' h => by
        have := congrArg Fin.val h
        simp only at this
        exact Fin.ext (by omega))
  have hix : ∀ x ∈ LinearMap.range ιx, Hi (b + 1) x := by
    rintro _ ⟨v, rfl⟩
    simp only [ιx, Fintype.linearCombination_apply, Hi]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact hi_mono (hi_basis _) (tdeg_high (by omega) _ (by simp only; omega))
  have hiy : ∀ y ∈ LinearMap.range ιy, Hi (a + 1) y := by
    rintro _ ⟨w, rfl⟩
    simp only [ιy, Fintype.linearCombination_apply, Hi]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact hi_mono (hi_basis _) (tdeg_high (by omega) _ (by simp only; omega))
  have hinjx : Function.Injective ιx := fun v v' h => by
    have := (Fintype.linearIndependent_iff.mp (hli _ Lb (by omega))) (v - v') (by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr h)
    funext j; exact sub_eq_zero.mp (this j)
  have hinjy : Function.Injective ιy := fun v v' h => by
    have := (Fintype.linearIndependent_iff.mp (hli _ La (by omega))) (v - v') (by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr h)
    funext j; exact sub_eq_zero.mp (this j)
  have hzero2 : ∀ x y : A, Hi (b + 1) x → Hi (a + 1) y → x * y = 0 := fun x y hx hy =>
    hi_zero_of_gt (hi_mul hx hy) (by omega)
  obtain ⟨u, v, c, hc⟩ := hq
  have hpol := polar_of_quadraticAlgorithm hc
  let J : Submodule K (A × A) := (LinearMap.range ιx).prod (LinearMap.range ιy)
  obtain ⟨Ls, Ks, -, -, hkill, hsup, hdim, hstuck⟩ := exists_kill u v Finset.univ J ⊤
  rw [top_inf_eq] at hsup
  have hpz : ∀ w ∈ Ls ⊓ J, ∀ w' ∈ Ls, w.1 * w'.2 + w'.1 * w.2 = 0 := by
    intro w hw w' hw'
    have he := hpol w w'
    simp only [totalDegreeTruncatedPolynomialMultiplication, LinearMap.mul_apply'] at he
    rw [he]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases htK : t ∈ Ks
    · rcases hkill t htK with h0 | h0
      · rw [h0 w (Submodule.mem_inf.mp hw).1, h0 w' hw', zero_mul, zero_mul, add_zero, zero_smul]
      · rw [h0 w (Submodule.mem_inf.mp hw).1, h0 w' hw', mul_zero, mul_zero, add_zero, zero_smul]
    · obtain ⟨h1, h2⟩ := hstuck t (Finset.mem_univ t) htK w hw
      rw [h1, h2, zero_mul, mul_zero, add_zero, zero_smul]
  have hmem : ∀ p : A × A, p ∈ Ls ⊔ J := fun p => by rw [hsup]; exact Submodule.mem_top
  have hbot : Ls ⊓ J = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp (Submodule.mem_inf.mp hw).2
    obtain ⟨l₁, hl₁, j₁, hj₁, h₁⟩ := Submodule.mem_sup.mp (hmem ((0 : A), e z))
    obtain ⟨l₂, hl₂, j₂, hj₂, h₂⟩ := Submodule.mem_sup.mp (hmem (e z, (0 : A)))
    obtain ⟨ha, hb⟩ := Submodule.mem_prod.mp hj₁
    obtain ⟨hc', hd⟩ := Submodule.mem_prod.mp hj₂
    have e₁ := hpz w hw l₁ hl₁
    have e₂ := hpz w hw l₂ hl₂
    rw [eq_sub_of_add_eq h₁] at e₁
    rw [eq_sub_of_add_eq h₂] at e₂
    simp only [Prod.fst_sub, Prod.snd_sub] at e₁ e₂
    have k1 : w.1 = w.1 * j₁.2 + j₁.1 * w.2 := by
      have : w.1 * (e z - j₁.2) + (0 - j₁.1) * w.2 = 0 := e₁
      rw [mul_sub, zero_sub, neg_mul, unit_mul_right z hz] at this
      rw [← sub_eq_zero, ← this]; abel
    have k2 : w.2 = j₂.1 * w.2 + w.1 * j₂.2 := by
      have : w.1 * (0 - j₂.2) + (e z - j₂.1) * w.2 = 0 := e₂
      rw [sub_mul, zero_sub, mul_neg, unit_mul_left z hz] at this
      rw [← sub_eq_zero, ← this]; abel
    have hx' := hix _ hx
    have hy' := hiy _ hy
    rw [hzero2 _ _ hx' (hiy _ hb), hzero2 _ _ (hix _ ha) hy', add_zero] at k1
    rw [hzero2 _ _ (hix _ hc') hy', hzero2 _ _ hx' (hiy _ hd), add_zero] at k2
    exact Prod.ext k1 k2
  have hJ : finrank K J = (L - Lb) + (L - La) := by
    rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod,
      LinearMap.finrank_range_of_inj hinjx, LinearMap.finrank_range_of_inj hinjy,
      Module.finrank_fin_fun, Module.finrank_fin_fun]
  have hcard : Ks.card = (L - Lb) + (L - La) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Ls J
    rw [hsup, hbot, finrank_bot, finrank_top] at h
    rw [finrank_top] at hdim
    have h2 : Ks.card = finrank K J := by
      rw [add_zero] at h
      rw [h] at hdim
      exact Nat.add_left_cancel hdim
    rw [h2, hJ]
  obtain ⟨σ, hσ⟩ := exists_retraction_of_sup_eq_top Ls J hsup
  let S := Submodule.span K ((Finset.univ \ Ks).image c : Set A)
  have hspan : S = ⊤ := span_top a b S fun i j => by
    obtain ⟨hl1, hj1⟩ := hσ (e i, 0)
    obtain ⟨hl2, hj2⟩ := hσ (0, e j)
    obtain ⟨hx1, hy1⟩ := Submodule.mem_prod.mp hj1
    obtain ⟨hx2, hy2⟩ := Submodule.mem_prod.mp hj2
    refine ⟨((e i, 0) - σ (e i, 0)).1, ((0, e j) - σ (0, e j)).2, hix _ hx1, hiy _ hy2, ?_⟩
    have hval := hpol (σ (e i, 0)) (σ (0, e j))
    simp only [totalDegreeTruncatedPolynomialMultiplication, LinearMap.mul_apply'] at hval
    have hS : (σ (e i, 0)).1 * (σ (0, e j)).2 + (σ (0, e j)).1 * (σ (e i, 0)).2 ∈ S := by
      rw [hval, ← Finset.sum_sdiff (Finset.subset_univ Ks)]
      rw [Finset.sum_eq_zero (s := Ks) (fun t ht => by
        rcases hkill t ht with h0 | h0
        · rw [h0 _ hl1, h0 _ hl2, zero_mul, zero_mul, add_zero, zero_smul]
        · rw [h0 _ hl1, h0 _ hl2, mul_zero, mul_zero, add_zero, zero_smul]), add_zero]
      refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      simp only [Finset.coe_image]
      exact ⟨t, ht, rfl⟩
    have hrest : (σ (0, e j)).1 * (σ (e i, 0)).2 = 0 := by
      have h1 : (σ (0, e j)).1 = -((0, e j) - σ (0, e j)).1 := by simp
      have h2 : (σ (e i, 0)).2 = -((e i, 0) - σ (e i, 0)).2 := by simp
      rw [h1, h2, neg_mul, mul_neg, neg_neg]
      exact hzero2 _ _ (hix _ hx2) (hiy _ hy1)
    rw [hrest, add_zero] at hS
    have h3 : (σ (e i, 0)).1 = StructAlg.basis i - ((e i, 0) - σ (e i, 0)).1 := by simp [e]
    have h4 : (σ (0, e j)).2 = StructAlg.basis j - ((0, e j) - σ (0, e j)).2 := by simp [e]
    rw [h3, h4] at hS
    exact hS
  have hfin : finrank K S ≤ ℓ - Ks.card := by
    have := finrank_span_finset_le_card (R := K) ((Finset.univ \ Ks).image c)
    have h2 := Finset.card_image_le (s := Finset.univ \ Ks) (f := c)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at h2
    exact this.trans h2
  rw [hspan, finrank_top, Module.finrank_eq_card_basis (StructAlg.basis : Basis _ K A),
    Fintype.card_fin] at hfin
  have hKle : Ks.card ≤ ℓ := (Finset.card_le_univ Ks).trans (by simp)
  omega

theorem quad_trunc_lower (r a b d : ℕ) (hd : b + a = d) (K : Type*) [Field K] :
    ((totalDegreeMonomials r d).length - (totalDegreeMonomials r b).length) +
    ((totalDegreeMonomials r d).length - (totalDegreeMonomials r a).length) +
    (totalDegreeMonomials r d).length ≤
      StraightLine.multiplicativeComplexity
        (bilinearPolynomials (totalDegreeTruncatedPolynomialMultiplication r d K)) := by
  subst hd
  exact le_multiplicativeComplexity_of_forall _ fun ℓ hℓ => quad_trunc_lower' r a b K ℓ hℓ

end Truncated

theorem main (r : ℕ) (h_r : 2 ≤ r) :
    ((OpenTanuki.bilinearRank (Catalogue.totalDegreeTruncatedPolynomialMultiplication r 2 ℂ) : ℕ) : ℚ) = (((1 : ℚ) + (r : ℚ)) + ((((3 : ℚ) * (r : ℚ)) * ((r : ℚ) + (1 : ℚ))) / (2 : ℚ))) := by
  have _ := h_r
  have hu := rank_le r ℂ
  have hl := trunc_lower r 1 1 2 rfl ℂ
  generalize OpenTanuki.bilinearRank (Catalogue.totalDegreeTruncatedPolynomialMultiplication r 2 ℂ) = R at hl hu ⊢
  rw [OpenTanuki.Phase1.length_totalDegreeMonomials_choose,
    OpenTanuki.Phase1.length_totalDegreeMonomials_choose] at hl
  have hA : (((r + 2).choose r : ℕ) : ℚ) = ((r : ℚ) + 2) * ((r : ℚ) + 1) / 2 := by
    rw [show r + 2 = r + 2 from rfl, Nat.choose_symm_add, Nat.cast_choose_two]
    push_cast
    ring
  have hB : (r + 1).choose r = r + 1 := by
    rw [Nat.choose_symm_add, Nat.choose_one_right]
  rw [hB] at hl
  have hBA : r + 1 ≤ (r + 2).choose r := by
    have : ((r + 1 : ℕ) : ℚ) ≤ (((r + 2).choose r : ℕ) : ℚ) := by
      rw [hA]; push_cast; nlinarith
    exact_mod_cast this
  apply le_antisymm
  · calc _ ≤ ((idxSet r).card : ℚ) := by exact_mod_cast hu
      _ = _ := by rw [card_idxSet]
  · have hq : ((((r + 2).choose r - (r + 1)) + ((r + 2).choose r - (r + 1)) + (r + 2).choose r : ℕ) : ℚ) ≤
        ((R : ℕ) : ℚ) := by
      exact_mod_cast hl
    push_cast [Nat.cast_sub hBA] at hq
    rw [hA] at hq
    linarith

end TotalDegreeTruncatedPolynomialAlgebras.R003755