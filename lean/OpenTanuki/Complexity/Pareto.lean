import Mathlib.Order.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-! Two-cost complexity: fronts, Pareto optimality, and optimal totals. A cost model is a
predicate `A p g` saying that some algorithm uses exactly `p` products and `g` other
operations. A front is a list of pairs that are realized, cover every realized pair from
below, and do not dominate each other. Its members are exactly the Pareto optimal pairs,
and its least total is the optimal total. -/

namespace OpenTanuki

/-- `x` dominates `y`: it is no larger in either coordinate and smaller in one. -/
def Dominates (x y : ℕ × ℕ) : Prop :=
  x.1 ≤ y.1 ∧ x.2 ≤ y.2 ∧ (x.1 < y.1 ∨ x.2 < y.2)

/-- The list `points` is the front of the cost model `atCost`. -/
structure IsFront (atCost : ℕ → ℕ → Prop) (points : List (ℕ × ℕ)) : Prop where
  realizes : ∀ x ∈ points, atCost x.1 x.2
  covers : ∀ p g, atCost p g → ∃ x ∈ points, x.1 ≤ p ∧ x.2 ≤ g
  minimal : ∀ x ∈ points, ∀ y ∈ points, x.1 ≤ y.1 → x.2 ≤ y.2 → x = y

/-- A pair realized by `A` and dominated by no realized pair. -/
def ParetoOptimal (A : ℕ → ℕ → Prop) (p g : ℕ) : Prop :=
  A p g ∧ ∀ q k, A q k → ¬ Dominates (q, k) (p, g)

/-- `k` is the least total `p + g` over the pairs realized by `A`. -/
structure OptimalTotal (A : ℕ → ℕ → Prop) (k : ℕ) : Prop where
  lower : ∀ p g, A p g → k ≤ p + g
  attains : ∃ p g, A p g ∧ p + g = k

namespace IsFront

variable {A : ℕ → ℕ → Prop} {P : List (ℕ × ℕ)}

theorem iff_budget (h : IsFront A P) (m k : ℕ) :
    (∃ p g, A p g ∧ p ≤ m ∧ g ≤ k) ↔ ∃ x ∈ P, x.1 ≤ m ∧ x.2 ≤ k := by
  constructor
  · rintro ⟨p, g, hA, hp, hg⟩
    obtain ⟨x, hx, h₁, h₂⟩ := h.covers p g hA
    exact ⟨x, hx, h₁.trans hp, h₂.trans hg⟩
  · rintro ⟨x, hx, h₁, h₂⟩
    exact ⟨_, _, h.realizes x hx, h₁, h₂⟩

/-- The members of a front are exactly the Pareto optimal pairs. -/
theorem mem_iff (h : IsFront A P) (p g : ℕ) : (p, g) ∈ P ↔ ParetoOptimal A p g := by
  constructor
  · intro hm
    refine ⟨h.realizes _ hm, ?_⟩
    rintro q k hq ⟨hq₁, hk₁, hlt⟩
    obtain ⟨⟨r, s⟩, hr, hr₁, hs₁⟩ := h.covers _ _ hq
    have he := h.minimal _ hr _ hm (hr₁.trans hq₁) (hs₁.trans hk₁)
    cases he
    simp only at hr₁ hs₁ hq₁ hk₁ hlt
    omega
  · rintro ⟨ha, hp⟩
    obtain ⟨⟨q, k⟩, hm, hq, hk⟩ := h.covers _ _ ha
    have ht := hp q k (h.realizes _ hm)
    simp only [Dominates] at ht hq hk
    have e : q = p := by omega
    have f : k = g := by omega
    rwa [← e, ← f]

/-- The optimal total from a front. -/
theorem optimalTotal {n : ℕ} (h : IsFront A P) (lb : ∀ x ∈ P, n ≤ x.1 + x.2)
    (ub : ∃ x ∈ P, x.1 + x.2 = n) : OptimalTotal A n where
  lower p g ha := by
    obtain ⟨x, hx, hp, hg⟩ := h.covers p g ha
    exact (lb x hx).trans (Nat.add_le_add hp hg)
  attains := by
    obtain ⟨x, hx, he⟩ := ub
    exact ⟨_, _, h.realizes _ hx, he⟩

end IsFront

end OpenTanuki
