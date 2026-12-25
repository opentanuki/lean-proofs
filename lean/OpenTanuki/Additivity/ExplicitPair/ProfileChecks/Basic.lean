import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith

/-!
# Profile checks: profiles, costs and the two short tests

Let `Z` be a modified core of the explicit pair. Its core has `q = 53` terms in format
`n₀ × n₁ × n₂ = 12 × 12 × 13`, and it is modified by three linear maps `L_i`. The *profile* of `Z`
is the triple `p = (p₀, p₁, p₂)` of ranks `p_i = rank L_i`, so `0 ≤ p_i ≤ n_i`. Write
`f_i = n_i - p_i` for the corank. A rank-`p` matrix of size `n × n` lies in a stratum of
dimension `p (2n - p)`, so the three maps depend on at most `D(p) = ∑ p_i (2 n_i - p_i)`
parameters, the *cost* of `p`.

The entries of a tensor of format `b₀ × b₁ × b₂` and rank at most `26` have transcendence degree at
most `26 (b₀ + b₁ + b₂ - 2)` over the base field. In the full format this is `26 (37 - 2)`. The
derivative of the entries of `Z` splits into the derivative with the maps `L_i` held constant and a
part that factors through the entries of the `L_i`, of rank at most `D(p)`. Hence `Z` has rank at
least `27` as soon as a lower bound for the rank of the first part exceeds `26 (37 - 2) + D(p)`.
The integer comparisons that supply such lower bounds are the subject of the modules in this
directory. They take Jacobian ranks as parameters: for a
format `b` and a number of terms `h`, `J b₀ b₁ b₂ h` stands for a lower bound on the transcendence
degree of the entries of a sum of `h` pure tensors in format `b` with generic factors, such as the
binary Jacobian ranks of `JacobianCertificates.lean`.

This module defines the profiles, the cost and two short tests.

* The projection test with loss `d ≤ min_i n_i - 4`: put `b_i = n_i - d` and
  `w = ⌊D(p) / (d + 1)⌋`. The test passes if `q - w > 0` and
  `J(b, q - w) - w (b₀ + b₁ + b₂) > 26 (b₀ + b₁ + b₂ - 2)`.
* The restricted tangent test: put `m_i = q` if `p_i = n_i` and `m_i = p_i` otherwise. The test
  passes if `J(n, q) - q ∑ f_i + 2q - ∑ m_i + max_i m_i > 26 (37 - 2) + D(p)`.

The profiles with `p₀ ≤ p₁` form the list `allProfiles` of length `1274`. The swap of the two
modes of width `12` exchanges `p₀` and `p₁`, so these profiles represent all profiles. The list
splits into the three profiles of the projection test (`projectionProfiles`), the `251` profiles
that pass the restricted tangent test with `J(n, q) = 1851` (`tangentProfiles`), and the remaining
`1020` profiles (`stripProfiles`), which are covered by the strip comparisons of
`Recurrences.lean` (checked in `StripComparisons.lean`).
-/

namespace OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-! ## Two helpers on natural numbers -/

/-- `⌈a / b⌉` for natural numbers `a` and `b > 0`. -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- The maximum of a list of natural numbers, and `0` for the empty list. -/
def maxList (l : List ℕ) : ℕ := l.foldl max 0

theorem le_foldl_max_init (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x l ih => exact le_trans (le_max_left a x) (ih _)

theorem le_foldl_max_of_mem {l : List ℕ} {x : ℕ} (h : x ∈ l) (a : ℕ) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_trans (le_max_right a x) (le_foldl_max_init _ _)
    · exact ih h _

theorem foldl_max_le {l : List ℕ} {a M : ℕ} (ha : a ≤ M) (h : ∀ x ∈ l, x ≤ M) :
    l.foldl max a ≤ M := by
  induction l generalizing a with
  | nil => exact ha
  | cons y l ih =>
    exact ih (max_le ha (h y (List.mem_cons_self ..))) fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem le_maxList_of_mem {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ maxList l :=
  le_foldl_max_of_mem h 0

theorem maxList_le {l : List ℕ} {M : ℕ} (h : ∀ x ∈ l, x ≤ M) : maxList l ≤ M :=
  foldl_max_le (Nat.zero_le _) h

theorem ceilDiv_le_self (a : ℕ) {b : ℕ} (hb : 0 < b) : ceilDiv a b ≤ a := by
  unfold ceilDiv
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Nat.div_eq_of_lt (by omega : b - 1 < b)]
  · refine (Nat.div_le_iff_le_mul_add_pred hb).2 ?_
    have : a ≤ b * a := Nat.le_mul_of_pos_left a hb
    omega

theorem ceilDiv_one (a : ℕ) : ceilDiv a 1 = a := by
  simp [ceilDiv]

theorem ceilDiv_mono {a a' : ℕ} (h : a ≤ a') (b : ℕ) : ceilDiv a b ≤ ceilDiv a' b :=
  Nat.div_le_div_right (by omega)

/-- `s + ⌈(x - s) / b⌉` is monotone in `s`, with truncated subtraction. -/
theorem add_ceilDiv_sub_mono_left {s s' : ℕ} (h : s ≤ s') (x : ℕ) {b : ℕ} (hb : 0 < b) :
    s + ceilDiv (x - s) b ≤ s' + ceilDiv (x - s') b := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine le_trans ih ?_
    show m + ceilDiv (x - m) b ≤ (m + 1) + ceilDiv (x - (m + 1)) b
    unfold ceilDiv
    rcases Nat.lt_or_ge m x with hxm | hxm
    swap
    · have h1 : x - m = 0 := by omega
      have h2 : x - (m + 1) = 0 := by omega
      rw [h1, h2, Nat.div_eq_of_lt (by omega : 0 + b - 1 < b)]
      omega
    · have h1 : x - m = (x - (m + 1)) + 1 := by omega
      rw [h1]
      have : (x - (m + 1) + 1 + b - 1) / b ≤ (x - (m + 1) + b - 1) / b + 1 := by
        rw [show x - (m + 1) + 1 + b - 1 = (x - (m + 1) + b - 1) + 1 by omega]
        refine (Nat.div_le_iff_le_mul_add_pred hb).2 ?_
        have := Nat.lt_mul_div_succ (x - (m + 1) + b - 1) hb
        rw [Nat.mul_add, Nat.mul_one] at this ⊢
        omega
      omega

/-- `s + ⌈(x - s) / b⌉` is monotone in both `s` and `x`. -/
theorem add_ceilDiv_sub_mono {s s' x x' : ℕ} (hs : s ≤ s') (hx : x ≤ x') {b : ℕ} (hb : 0 < b) :
    s + ceilDiv (x - s) b ≤ s' + ceilDiv (x' - s') b :=
  le_trans (add_ceilDiv_sub_mono_left hs x hb)
    (Nat.add_le_add_left (ceilDiv_mono (Nat.sub_le_sub_right hx _) b) _)

/-! ## Constants and profiles -/

/-- The number of terms of the cores. -/
def q : ℕ := 53

/-- The width `n_i` of mode `i` of the core format `12 × 12 × 13`, and `0` for `i > 2`. -/
def width (i : ℕ) : ℕ := [12, 12, 13].getD i 0

/-- The sum `g 0 + g 1 + g 2` over the three modes. -/
def sum3 (g : ℕ → ℕ) : ℕ := g 0 + g 1 + g 2

/-- The maximum `max (g 0) (max (g 1) (g 2))` over the three modes. -/
def max3 (g : ℕ → ℕ) : ℕ := max (g 0) (max (g 1) (g 2))

/-- The product `g 0 * g 1 * g 2` over the three modes. -/
def prod3 (g : ℕ → ℕ) : ℕ := g 0 * g 1 * g 2

/-- A profile `(p₀, p₁, p₂)`: the ranks of the three maps of a modified core. -/
abbrev Profile : Type := ℕ × ℕ × ℕ

/-- The entry `p_i` of a profile, and `0` for `i > 2`. -/
def Profile.get (p : Profile) (i : ℕ) : ℕ := [p.1, p.2.1, p.2.2].getD i 0

/-- The corank `f_i = n_i - p_i` of mode `i`. -/
def corank (p : Profile) (i : ℕ) : ℕ := width i - p.get i

/-- The cost `D(p) = ∑ p_i (2 n_i - p_i)`: the number of parameters of three maps of ranks
`p₀, p₁, p₂` on the three modes. -/
def cost (p : Profile) : ℕ := sum3 fun i => p.get i * (2 * width i - p.get i)

/-- The threshold `26 (37 - 2) + D(p)` that a lower bound for the transcendence degree of the
entries of a modified core of profile `p` must exceed. -/
def threshold (p : Profile) : ℕ := 26 * (sum3 width - 2) + cost p

theorem sum3_width : sum3 width = 37 := rfl

/-! ## The projection test -/

/-- The projection test of a profile `p` with loss `d`. Put `b_i = n_i - d` and
`w = ⌊D(p) / (d + 1)⌋`. The test passes if `q - w > 0` and
`J(b, q - w) - w (b₀ + b₁ + b₂) > 26 (b₀ + b₁ + b₂ - 2)`, where `J b₀ b₁ b₂ h` is a lower bound for
the transcendence degree of the entries of a generic sum of `h` pure tensors in format `b`. -/
def ProjectionTestAt (J : ℕ → ℕ → ℕ → ℕ → ℕ) (p : Profile) (d : ℕ) : Prop :=
  let b : ℕ → ℕ := fun i => width i - d
  let w := cost p / (d + 1)
  0 < q - w ∧ 26 * ((sum3 b : ℤ) - 2) < (J (b 0) (b 1) (b 2) (q - w) : ℤ) - w * sum3 b

/-- The projection test of a profile `p`: it passes with some loss `d ≤ min_i n_i - 4 = 8`. -/
def ProjectionTest (J : ℕ → ℕ → ℕ → ℕ → ℕ) (p : Profile) : Prop :=
  ∃ d, d ≤ 12 - 4 ∧ ProjectionTestAt J p d

/-! ## The restricted tangent test -/

/-- The bound `m_i` on the number of terms whose factor in mode `i` lies in the image of `L_i`:
`m_i = q` if `p_i = n_i`, and `m_i = p_i` otherwise. -/
def membership (p : Profile) (i : ℕ) : ℕ := if p.get i = width i then q else p.get i

/-- The restricted tangent bound `J(n, q) - q ∑ f_i + 2q - ∑ m_i + max_i m_i`, where `J₀` is a
lower bound for the transcendence degree of the entries of a generic sum of `q` pure tensors in the
full format `12 × 12 × 13`. -/
def restrictedBound (J₀ : ℕ) (p : Profile) : ℤ :=
  (J₀ : ℤ) - q * sum3 (corank p) + 2 * q - sum3 (membership p) + max3 (membership p)

/-- The restricted tangent test of a profile `p`:
`J(n, q) - q ∑ f_i + 2q - ∑ m_i + max_i m_i > 26 (37 - 2) + D(p)`. -/
def RestrictedTest (J₀ : ℕ) (p : Profile) : Prop := (threshold p : ℤ) < restrictedBound J₀ p

instance (J₀ : ℕ) (p : Profile) : Decidable (RestrictedTest J₀ p) :=
  inferInstanceAs (Decidable (_ < _))

/-- The restricted tangent test only gets easier as the Jacobian bound grows. -/
theorem RestrictedTest.mono {J₀ J₀' : ℕ} {p : Profile} (h : RestrictedTest J₀ p) (hJ : J₀ ≤ J₀') :
    RestrictedTest J₀' p := by
  unfold RestrictedTest restrictedBound at *
  have : (J₀ : ℤ) ≤ J₀' := by exact_mod_cast hJ
  linarith

/-! ## The lists of profiles -/

/-- All profiles `(p₀, p₁, p₂)` with `p₀ ≤ 12`, `p₁ ≤ 12`, `p₂ ≤ 13` and `p₀ ≤ p₁`, in
lexicographic order. -/
def allProfiles : List Profile :=
  (List.range 13).flatMap fun a => (List.range 13).flatMap fun b =>
    (List.range 14).filterMap fun c => if a ≤ b then some (a, b, c) else none

theorem mem_allProfiles {p : Profile} :
    p ∈ allProfiles ↔ p.1 ≤ 12 ∧ p.2.1 ≤ 12 ∧ p.2.2 ≤ 13 ∧ p.1 ≤ p.2.1 := by
  obtain ⟨a, b, c⟩ := p
  simp only [allProfiles, List.mem_flatMap, List.mem_range, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha, b', hb, c', hc, hab, rfl, rfl, rfl⟩
    omega
  · rintro ⟨ha, hb, hc, hab⟩
    exact ⟨a, by omega, b, by omega, c, by omega, hab, rfl, rfl, rfl⟩

/-- There are `1274 = 91 · 14` profiles with `p₀ ≤ p₁`. -/
theorem allProfiles_length : allProfiles.length = 1274 := by
  decide +kernel

/-- The swap of the two modes of width `12` maps every profile into `allProfiles`: either `p` or
`(p₁, p₀, p₂)` lies in it. -/
theorem mem_allProfiles_or_swap {p : Profile} (h₀ : p.1 ≤ 12) (h₁ : p.2.1 ≤ 12)
    (h₂ : p.2.2 ≤ 13) : p ∈ allProfiles ∨ (p.2.1, p.1, p.2.2) ∈ allProfiles := by
  simp only [mem_allProfiles]
  omega

/-- The cost and the threshold are invariant under the swap of the two modes of width `12`. -/
theorem cost_swap (p : Profile) : cost (p.2.1, p.1, p.2.2) = cost p := by
  simp only [cost, sum3, Profile.get, width, List.getD_cons_zero, List.getD_cons_succ]
  ac_rfl

/-- The three profiles covered by the projection test: `(0, 0, 0)`, `(0, 0, 1)` and `(0, 1, 0)`. -/
def projectionProfiles : List Profile := [(0, 0, 0), (0, 0, 1), (0, 1, 0)]

/-- The profiles that pass the restricted tangent test with the Jacobian bound `1851`. -/
def tangentProfiles : List Profile := allProfiles.filter fun p => decide (RestrictedTest 1851 p)

/-- The profiles that are neither projection profiles nor pass the restricted tangent test with
the Jacobian bound `1851`. -/
def stripProfiles : List Profile :=
  allProfiles.filter fun p => decide (p ∉ projectionProfiles ∧ ¬ RestrictedTest 1851 p)

theorem tangentProfiles_length : tangentProfiles.length = 251 := by
  decide +kernel

theorem stripProfiles_length : stripProfiles.length = 1020 := by
  decide +kernel

theorem projectionProfiles_subset : ∀ p ∈ projectionProfiles, p ∈ allProfiles := by
  decide +kernel

/-- No projection profile passes the restricted tangent test with the bound `1851`, so the three
lists are disjoint. -/
theorem projectionProfiles_not_restricted : ∀ p ∈ projectionProfiles, ¬ RestrictedTest 1851 p := by
  decide +kernel

/-- Every profile with `p₀ ≤ p₁` is a projection profile, a tangent profile or a strip profile. -/
theorem mem_cover {p : Profile} (hp : p ∈ allProfiles) :
    p ∈ projectionProfiles ∨ p ∈ tangentProfiles ∨ p ∈ stripProfiles := by
  by_cases h₁ : p ∈ projectionProfiles
  · exact Or.inl h₁
  by_cases h₂ : RestrictedTest 1851 p
  · exact Or.inr (Or.inl (List.mem_filter.2 ⟨hp, decide_eq_true h₂⟩))
  · exact Or.inr (Or.inr (List.mem_filter.2 ⟨hp, decide_eq_true ⟨h₁, h₂⟩⟩))

theorem mem_stripProfiles {p : Profile} :
    p ∈ stripProfiles ↔ p ∈ allProfiles ∧ p ∉ projectionProfiles ∧ ¬ RestrictedTest 1851 p := by
  simp [stripProfiles]

theorem mem_tangentProfiles {p : Profile} :
    p ∈ tangentProfiles ↔ p ∈ allProfiles ∧ RestrictedTest 1851 p := by
  simp [tangentProfiles]

end OpenTanuki.Additivity.ExplicitPair.ProfileCheck
