import Catalogue.BrauerAlgebras
import Catalogue.Properties.DiagramStacking
import Catalogue.Properties.Families.DiagramAlgebras
import Mathlib.Data.List.GetD

/-! The Brauer algebras `B_n(δ)` are associative and unital for every `n` (record O000259).

A Brauer diagram is stored as the list of partners of a perfect matching of the points
`0, …, 2n - 1` (`IsMatching`), whose relation links each point to itself and to its partner
(`mlayer`). The product places `d₁` above `d₂`, follows each strand from an outer point
(`TemperleyLiebAlgebras.follow`), and counts the closed loops (`TemperleyLiebAlgebras.loops`).

* A walk that applies two involutions alternately repeats a point first either at a fixed point of
  one of them or by returning to its start after an even number of steps (`walk_reflect`); so a
  walk from an outer point does not repeat itself while it crosses the middle row
  (`walk_injective_of_start`), and a walk that stays in the middle row is periodic.
* Hence the strand from an outer point `x` leaves the middle row within `n + 1` steps, at the outer
  point `s` that `follow` returns, and the outer points connected to `x` are `x` and `s`
  (`follow_spec`); the stacked list is a perfect matching whose strands are those of the stacking
  of `Catalogue.Properties.DiagramStacking` (`stack_isMatching`, `mlayer_stack`), and `loops` is
  its number `κ` of components in the middle row (`loops_eq_kappa`).
* The lists of pairs of `BrauerAlgebras.matchingsAux` are the perfect matchings, each produced
  once (`pf_spec`, `exists_matchingsAux`, `matchingsAux_inj`), so the Brauer diagrams are exactly
  the perfect matchings, without repetition (`mem_diagrams`, `nodup_diagrams`).
* Associativity of stacking and the cocycle law of `κ` then give associativity (`isAssociative`),
  and the matching of each top point with the bottom point below it is the identity
  (`isUnital`). -/

namespace Catalogue.Properties.BrauerAlgebraStacking

open Relation DiagramStacking

/-! ### Alternating walks of two involutions -/

section Walk

variable (α β : ℕ → ℕ)

/-- The involution applied at step `k` of the walk: `α` at even steps and `β` at odd steps. -/
def inv (k : ℕ) : ℕ → ℕ := if k % 2 = 0 then α else β

/-- The walk from `p` that applies `α` and `β` alternately, starting with `α`. -/
def walk (p : ℕ) : ℕ → ℕ
  | 0 => p
  | k + 1 => inv α β k (walk p k)

variable {α β}

theorem walk_succ (p k : ℕ) : walk α β p (k + 1) = inv α β k (walk α β p k) := rfl

theorem inv_invol (hα : ∀ p, α (α p) = p) (hβ : ∀ p, β (β p) = p) (k p : ℕ) :
    inv α β k (inv α β k p) = p := by
  unfold inv; split_ifs
  · exact hα p
  · exact hβ p

theorem inv_walk_succ (hα : ∀ p, α (α p) = p) (hβ : ∀ p, β (β p) = p) (p k : ℕ) :
    inv α β k (walk α β p (k + 1)) = walk α β p k := by
  rw [walk_succ, inv_invol hα hβ]

theorem inv_congr {k k' : ℕ} (h : k % 2 = k' % 2) : inv α β k = inv α β k' := by
  unfold inv; rw [h]

/-- The walk from `α p` that starts with `β` is the walk from `p` shifted by one step. -/
theorem walk_succ_swap (p k : ℕ) : walk α β p (k + 1) = walk β α (α p) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [walk_succ, ih, walk_succ]
    unfold inv
    by_cases h : k % 2 = 0
    · have : (k + 1) % 2 ≠ 0 := by omega
      simp [h, this]
    · have : (k + 1) % 2 = 0 := by omega
      simp [h, this]

/-- The first repetition of a walk: either some step fixes its point, or the walk returns to its
start after an even number `c` of distinct steps. -/
theorem walk_reflect (hα : ∀ p, α (α p) = p) (hβ : ∀ p, β (β p) = p) (p : ℕ) :
    ∀ j i, i < j → walk α β p i = walk α β p j →
      (∃ k < j, inv α β k (walk α β p k) = walk α β p k) ∨
      (∃ c, 2 ≤ c ∧ c ≤ j ∧ c % 2 = 0 ∧ walk α β p c = walk α β p 0 ∧
        ∀ a b, a < b → b < c → walk α β p a ≠ walk α β p b) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij heq
  by_cases hrep : ∃ a b, a < b ∧ b < j ∧ walk α β p a = walk α β p b
  · obtain ⟨a, b, hab, hbj, h⟩ := hrep
    rcases ih b hbj a hab h with ⟨k, hk, h⟩ | ⟨c, h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨k, hk.trans hbj, h⟩
    · exact Or.inr ⟨c, h1, h2.trans hbj.le, h3, h4, h5⟩
  have hdist : ∀ a b, a < b → b < j → walk α β p a ≠ walk α β p b :=
    fun a b hab hbj h => hrep ⟨a, b, hab, hbj, h⟩
  by_cases h1 : j = i + 1
  · subst h1
    exact Or.inl ⟨i, by omega, by rw [← walk_succ, ← heq]⟩
  by_cases h2 : (j - i) % 2 = 0
  · by_cases hi : i = 0
    · subst hi
      exact Or.inr ⟨j, by omega, le_rfl, by omega, heq.symm, hdist⟩
    · exfalso
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      apply hdist i' j' (by omega) (by omega)
      rw [← inv_walk_succ hα hβ p i', heq, inv_congr (k' := j') (by omega), inv_walk_succ hα hβ]
  · exfalso
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    apply hdist (i + 1) j' (by omega) (by omega)
    rw [walk_succ, heq, inv_congr (k' := j') (by omega), inv_walk_succ hα hβ]

/-- A walk that starts at a point fixed by `β` and moved by `α`, and whose later points up to step
`N - 1` are moved by both involutions, does not repeat a point up to step `N`. -/
theorem walk_injective_of_start (hα : ∀ p, α (α p) = p) (hβ : ∀ p, β (β p) = p) {x : ℕ}
    (hx : β x = x) (hαx : α x ≠ x) {N : ℕ}
    (hN : ∀ k, 1 ≤ k → k < N → α (walk α β x k) ≠ walk α β x k ∧ β (walk α β x k) ≠ walk α β x k)
    {i j : ℕ} (hij : i < j) (hj : j ≤ N) : walk α β x i ≠ walk α β x j := by
  intro heq
  rcases walk_reflect hα hβ x j i hij heq with ⟨k, hk, h⟩ | ⟨c, hc2, hcj, hceven, hc, hdist⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact hαx (by simpa [inv, walk] using h)
    · have := hN k hk0 (by omega)
      unfold inv at h; split_ifs at h
      · exact this.1 h
      · exact this.2 h
  · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    apply hdist 0 c' (by omega) (by omega)
    have : walk α β x c' = inv α β c' (walk α β x (c' + 1)) := (inv_walk_succ hα hβ x c').symm
    rw [this, hc]
    have hinv : inv α β c' = β := by simp [inv, show c' % 2 ≠ 0 by omega]
    rw [hinv]; exact hx.symm

/-- A walk of period `c` with `c` even repeats with period `c`. -/
theorem walk_add_period {p c : ℕ} (hc : c % 2 = 0) (h : walk α β p c = walk α β p 0) (k : ℕ) :
    walk α β p (k + c) = walk α β p k := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [show k + 1 + c = (k + c) + 1 by omega, walk_succ, ih, walk_succ,
      inv_congr (k' := k) (by omega)]

end Walk

/-! ### The three rows of two matchings -/

section Matching

variable (n : ℕ)

/-- The list `d` of partners is a perfect matching of the points `0, …, 2n - 1`: each point has a
partner below `2n` other than itself, whose partner is the point. -/
def IsMatching (d : List ℕ) : Prop :=
  ∀ x, x < 2 * n → d.getD x 0 < 2 * n ∧ d.getD x 0 ≠ x ∧ d.getD (d.getD x 0) 0 = x

/-- The relation of a matching: each point is linked to itself and to its partner. -/
def mlayer (d : List ℕ) (x y : ℕ) : Prop := x = y ∨ (x < 2 * n ∧ y = d.getD x 0)

variable (d₁ d₂ : List ℕ)

/-- The strand of the upper diagram at a point of the three rows (the identity on the bottom
row). -/
def up (p : ℕ) : ℕ := if p < 2 * n then d₁.getD p 0 else p

/-- The strand of the lower diagram at a point of the three rows (the identity on the top row). -/
def down (p : ℕ) : ℕ := if n ≤ p ∧ p < 3 * n then n + d₂.getD (p - n) 0 else p

variable {n d₁ d₂}

section
variable (h₁ : IsMatching n d₁) (h₂ : IsMatching n d₂)
include h₁

theorem up_up (p : ℕ) : up n d₁ (up n d₁ p) = p := by
  unfold up
  by_cases hp : p < 2 * n
  · have := h₁ p hp
    simp only [hp, ite_true, this.1, this.2.2]
  · simp only [hp, ite_false]

theorem up_lt {p : ℕ} (hp : p < 2 * n) : up n d₁ p < 2 * n := by
  simp only [up, hp, ite_true]; exact (h₁ p hp).1

theorem up_ne {p : ℕ} (hp : p < 2 * n) : up n d₁ p ≠ p := by
  simp only [up, hp, ite_true]; exact (h₁ p hp).2.1

omit h₁ in
theorem up_of_ge {p : ℕ} (hp : 2 * n ≤ p) : up n d₁ p = p := by
  simp only [up, show ¬ p < 2 * n by omega, ite_false]

end

section
variable (h₂ : IsMatching n d₂)
include h₂

theorem down_down (p : ℕ) : down n d₂ (down n d₂ p) = p := by
  unfold down
  by_cases hp : n ≤ p ∧ p < 3 * n
  · have := h₂ (p - n) (by omega)
    have h' : n ≤ n + d₂.getD (p - n) 0 ∧ n + d₂.getD (p - n) 0 < 3 * n := by omega
    simp only [hp, h', and_self, ite_true, Nat.add_sub_cancel_left, this.2.2]
    omega
  · simp only [hp, ite_false]

theorem down_mem {p : ℕ} (hp : n ≤ p ∧ p < 3 * n) : n ≤ down n d₂ p ∧ down n d₂ p < 3 * n := by
  simp only [down, hp, and_self, ite_true]; have := (h₂ (p - n) (by omega)).1; omega

theorem down_ne {p : ℕ} (hp : n ≤ p ∧ p < 3 * n) : down n d₂ p ≠ p := by
  simp only [down, hp, and_self, ite_true]; have := (h₂ (p - n) (by omega)).2.1; omega

omit h₂ in
theorem down_of_lt {p : ℕ} (hp : p < n) : down n d₂ p = p := by
  simp only [down, show ¬ (n ≤ p ∧ p < 3 * n) by omega, ite_false]

end

theorem link3_mlayer {p q : ℕ} (h₁ : IsMatching n d₁) (h₂ : IsMatching n d₂)
    (h : link3 n (mlayer n d₁) (mlayer n d₂) p q) :
    q = p ∨ q = up n d₁ p ∨ q = down n d₂ p := by
  rcases h with ⟨hp, hq, h | h⟩ | ⟨hp, hq, hp', hq', h | h⟩
  · rcases h with rfl | ⟨-, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by simp [up, hp]))
  · rcases h with rfl | ⟨-, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by simp only [up, hp, ite_true]; exact ((h₁ q hq).2.2).symm))
  · rcases h with h | ⟨-, h⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (by simp only [down, hp, hp', and_self, ite_true]; omega))
  · rcases h with h | ⟨-, h⟩
    · exact Or.inl (by omega)
    · refine Or.inr (Or.inr ?_)
      simp only [down, hp, hp', and_self, ite_true]
      have := (h₂ (q - n) (by omega)).2.2
      rw [← h] at this; omega

theorem conn3_up (h₁ : IsMatching n d₁) (p : ℕ) :
    conn3 n (mlayer n d₁) (mlayer n d₂) p (up n d₁ p) := by
  by_cases h : p < 2 * n
  · exact .single (Or.inl ⟨h, up_lt h₁ h, Or.inl (Or.inr ⟨h, by simp [up, h]⟩)⟩)
  · rw [up_of_ge (by omega)]; exact .refl

theorem conn3_down (h₂ : IsMatching n d₂) {p : ℕ} (hp : p < 3 * n) :
    conn3 n (mlayer n d₁) (mlayer n d₂) p (down n d₂ p) := by
  by_cases h : n ≤ p
  · have hm := down_mem h₂ ⟨h, hp⟩
    refine .single (Or.inr ⟨h, hm.1, hp, hm.2, Or.inl (Or.inr ⟨by omega, ?_⟩)⟩)
    simp only [down, h, hp, and_self, ite_true]; omega
  · rw [down_of_lt (by omega)]; exact .refl

theorem up_lt3 (h₁ : IsMatching n d₁) {p : ℕ} (hp : p < 3 * n) : up n d₁ p < 3 * n := by
  by_cases h : p < 2 * n
  · have := up_lt h₁ h; omega
  · rwa [up_of_ge (by omega)]

theorem down_lt3 (h₂ : IsMatching n d₂) {p : ℕ} (hp : p < 3 * n) : down n d₂ p < 3 * n := by
  by_cases h : n ≤ p
  · exact (down_mem h₂ ⟨h, hp⟩).2
  · rwa [down_of_lt (by omega)]

/-- A set of points that contains `p` and is closed under the strands of both diagrams contains
every point connected to `p`. -/
theorem conn3_closed (h₁ : IsMatching n d₁) (h₂ : IsMatching n d₂) {P : ℕ → Prop}
    (hup : ∀ q, P q → P (up n d₁ q)) (hdown : ∀ q, P q → P (down n d₂ q)) {p q : ℕ} (hp : P p)
    (h : conn3 n (mlayer n d₁) (mlayer n d₂) p q) : P q := by
  induction h with
  | refl => exact hp
  | @tail b c _ hbc ih =>
    rcases link3_mlayer h₁ h₂ hbc with rfl | rfl | rfl
    · exact ih
    · exact hup _ ih
    · exact hdown _ ih

/-! ### Following a strand -/

/-- The strands applied by the walk from a point at which the upper diagram (`b`) or the lower
diagram (`¬ b`) is applied first. -/
def first (b : Bool) : ℕ → ℕ := if b then up n d₁ else down n d₂

/-- The strand applied second. -/
def second (b : Bool) : ℕ → ℕ := if b then down n d₂ else up n d₁

/-- The walk from the point `p` of the three rows. -/
def W (b : Bool) (p : ℕ) : ℕ → ℕ := walk (first (n := n) (d₁ := d₁) (d₂ := d₂) b)
  (second (n := n) (d₁ := d₁) (d₂ := d₂) b) p

theorem W_succ (b : Bool) (p k : ℕ) :
    W (n := n) (d₁ := d₁) (d₂ := d₂) b p (k + 1) =
      W (n := n) (d₁ := d₁) (d₂ := d₂) (!b) (first (n := n) (d₁ := d₁) (d₂ := d₂) b p) k := by
  unfold W
  rw [walk_succ_swap]
  cases b <;> rfl

/-- `follow` in the coordinates of the three rows: the walk at the point `p` that applies the upper
diagram first (`b`) or the lower one. -/
def F (f : ℕ) (b : Bool) (p : ℕ) : ℕ :=
  if b then TemperleyLiebAlgebras.follow n d₁ d₂ f true p
  else TemperleyLiebAlgebras.follow n d₁ d₂ f false (p - n)

/-- The point of the stacked diagram at an outer point of the three rows. -/
def sc (q : ℕ) : ℕ := if q < n then q else q - n

/-- The middle row. -/
def Mid (q : ℕ) : Prop := n ≤ q ∧ q < 2 * n

/-- The points at which the walk may start. -/
def Valid (b : Bool) (p : ℕ) : Prop := if b then p < 2 * n else n ≤ p ∧ p < 3 * n

theorem F_walk (h₁ : IsMatching n d₁) (h₂ : IsMatching n d₂) :
    ∀ j f b p, 1 ≤ j → j ≤ f → Valid (n := n) b p →
      (∀ k, 1 ≤ k → k < j → Mid (n := n) (W (n := n) (d₁ := d₁) (d₂ := d₂) b p k)) →
      ¬ Mid (n := n) (W (n := n) (d₁ := d₁) (d₂ := d₂) b p j) →
      F (n := n) (d₁ := d₁) (d₂ := d₂) f b p = sc (n := n) (W (n := n) (d₁ := d₁) (d₂ := d₂) b p j) := by
  intro j
  induction j with
  | zero => intro f b p h; omega
  | succ j ih =>
    intro f b p _ hjf hv hmid hend
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    cases b with
    | true =>
      simp only [Valid, ite_true] at hv
      have hW1 : W (n := n) (d₁ := d₁) (d₂ := d₂) true p 1 = up n d₁ p := rfl
      have e : F (n := n) (d₁ := d₁) (d₂ := d₂) (f + 1) true p =
          if up n d₁ p < n then up n d₁ p
          else F (n := n) (d₁ := d₁) (d₂ := d₂) f false (up n d₁ p) := by
        simp only [F, ite_true, Bool.false_eq_true, ite_false, TemperleyLiebAlgebras.follow, up, hv]
      rw [e]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [hW1] at hend
        have hlt := up_lt h₁ hv
        have : up n d₁ p < n := by unfold Mid at hend; omega
        simp only [Nat.zero_add, hW1, this, ite_true, sc]
      · have hm := hmid 1 le_rfl (by omega)
        rw [hW1] at hm
        have : ¬ up n d₁ p < n := by unfold Mid at hm; omega
        simp only [this, ite_false]
        rw [W_succ]
        refine ih f false _ hj (by omega) ?_ (fun k hk hkj => ?_) ?_
        · simp only [Valid, Bool.false_eq_true, ite_false]; unfold Mid at hm; omega
        · have := hmid (k + 1) (by omega) (by omega)
          rwa [W_succ] at this
        · rwa [W_succ] at hend
    | false =>
      simp only [Valid, Bool.false_eq_true, ite_false] at hv
      have hW1 : W (n := n) (d₁ := d₁) (d₂ := d₂) false p 1 = down n d₂ p := rfl
      have hd : down n d₂ p = n + d₂.getD (p - n) 0 := by simp [down, hv]
      have e : F (n := n) (d₁ := d₁) (d₂ := d₂) (f + 1) false p =
          if 2 * n ≤ down n d₂ p then down n d₂ p - n
          else F (n := n) (d₁ := d₁) (d₂ := d₂) f true (down n d₂ p) := by
        simp only [F, Bool.false_eq_true, ite_false, ite_true, TemperleyLiebAlgebras.follow, hd]
        by_cases hz : n ≤ d₂.getD (p - n) 0
        · have : 2 * n ≤ n + d₂.getD (p - n) 0 := by omega
          simp only [hz, this, ite_true]; omega
        · have : ¬ 2 * n ≤ n + d₂.getD (p - n) 0 := by omega
          simp only [hz, this, ite_false]
      rw [e]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [hW1] at hend
        have hlt := down_mem h₂ hv
        have : 2 * n ≤ down n d₂ p := by unfold Mid at hend; omega
        have h' : ¬ down n d₂ p < n := by omega
        simp only [Nat.zero_add, hW1, this, h', ite_true, ite_false, sc]
      · have hm := hmid 1 le_rfl (by omega)
        rw [hW1] at hm
        have : ¬ 2 * n ≤ down n d₂ p := by unfold Mid at hm; omega
        simp only [this, ite_false]
        rw [W_succ]
        refine ih f true _ hj (by omega) ?_ (fun k hk hkj => ?_) ?_
        · simp only [Valid, ite_true]; unfold Mid at hm; omega
        · have := hmid (k + 1) (by omega) (by omega)
          rwa [W_succ] at this
        · rwa [W_succ] at hend

theorem first_first (h₁ : IsMatching n d₁) (h₂ : IsMatching n d₂) (b : Bool) (q : ℕ) :
    first (n := n) (d₁ := d₁) (d₂ := d₂) b (first (n := n) (d₁ := d₁) (d₂ := d₂) b q) = q := by
  cases b
  · exact down_down h₂ q
  · exact up_up h₁ q

theorem second_second (h₁ : IsMatching n d₁) (h₂ : IsMatching n d₂) (b : Bool) (q : ℕ) :
    second (n := n) (d₁ := d₁) (d₂ := d₂) b (second (n := n) (d₁ := d₁) (d₂ := d₂) b q) = q := by
  cases b
  · exact up_up h₁ q
  · exact down_down h₂ q

theorem inv_cases (b : Bool) (k : ℕ) :
    inv (first (n := n) (d₁ := d₁) (d₂ := d₂) b) (second (n := n) (d₁ := d₁) (d₂ := d₂) b) k =
      up n d₁ ∨
    inv (first (n := n) (d₁ := d₁) (d₂ := d₂) b) (second (n := n) (d₁ := d₁) (d₂ := d₂) b) k =
      down n d₂ := by
  unfold inv first second
  split_ifs <;> simp

theorem W_lt3 (h₁ : IsMatching n d₁) (h₂ : IsMatching n d₂) (b : Bool) {p : ℕ} (hp : p < 3 * n)
    (k : ℕ) : W (n := n) (d₁ := d₁) (d₂ := d₂) b p k < 3 * n := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    unfold W at ih ⊢
    rw [walk_succ]
    rcases inv_cases (n := n) (d₁ := d₁) (d₂ := d₂) b k with h | h <;> rw [h]
    · exact up_lt3 h₁ ih
    · exact down_lt3 h₂ ih

theorem conn3_W (h₁ : IsMatching n d₁) (h₂ : IsMatching n d₂) (b : Bool) {p : ℕ} (hp : p < 3 * n)
    (k : ℕ) : conn3 n (mlayer n d₁) (mlayer n d₂) p (W (n := n) (d₁ := d₁) (d₂ := d₂) b p k) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    refine ih.trans ?_
    have hk := W_lt3 h₁ h₂ b hp k
    unfold W at hk ⊢
    rw [walk_succ]
    rcases inv_cases (n := n) (d₁ := d₁) (d₂ := d₂) b k with h | h <;> rw [h]
    · exact conn3_up h₁ _
    · exact conn3_down h₂ hk

/-- Each of the two strands is applied at step `k` or at step `k + 1` of a walk. -/
theorem strand_eq_inv (b : Bool) (k : ℕ) :
    (up n d₁ = inv (first (n := n) (d₁ := d₁) (d₂ := d₂) b) (second (n := n) (d₁ := d₁) (d₂ := d₂) b) k ∨
      up n d₁ = inv (first (n := n) (d₁ := d₁) (d₂ := d₂) b) (second (n := n) (d₁ := d₁) (d₂ := d₂) b) (k + 1)) ∧
    (down n d₂ = inv (first (n := n) (d₁ := d₁) (d₂ := d₂) b) (second (n := n) (d₁ := d₁) (d₂ := d₂) b) k ∨
      down n d₂ = inv (first (n := n) (d₁ := d₁) (d₂ := d₂) b) (second (n := n) (d₁ := d₁) (d₂ := d₂) b) (k + 1)) := by
  unfold inv first second
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have h' : (k + 1) % 2 ≠ 0 := by omega
    cases b <;> simp [h, h']
  · have h' : (k + 1) % 2 = 0 := by omega
    have h'' : k % 2 ≠ 0 := by omega
    cases b <;> simp [h', h'']

/-- The strand from an outer point `x < 2n` of the stacked picture ends at the outer point `s`
returned by `follow`; `s ≠ x`, and the outer points connected to `x` are `x` and `s`. -/
theorem follow_spec (h₁ : IsMatching n d₁) (h₂ : IsMatching n d₂) {x : ℕ} (hx : x < 2 * n) :
    TemperleyLiebAlgebras.follow n d₁ d₂ (2 * n + 1) (decide (x < n)) x < 2 * n ∧
    TemperleyLiebAlgebras.follow n d₁ d₂ (2 * n + 1) (decide (x < n)) x ≠ x ∧
    ∀ y, y < 2 * n → (conn3 n (mlayer n d₁) (mlayer n d₂) (outer n x) (outer n y) ↔
      y = x ∨ y = TemperleyLiebAlgebras.follow n d₁ d₂ (2 * n + 1) (decide (x < n)) x) := by
  set b := decide (x < n) with hb
  set p₀ := outer n x with hp₀
  have hp3 : p₀ < 3 * n := outer_lt hx
  set w := W (n := n) (d₁ := d₁) (d₂ := d₂) b p₀ with hw
  have hα := first_first h₁ h₂ b
  have hβ := second_second h₁ h₂ b
  have hv : Valid (n := n) b p₀ := by
    simp only [Valid, hb, hp₀, outer]; by_cases h : x < n <;> simp [h] <;> omega
  have hβ0 : second (n := n) (d₁ := d₁) (d₂ := d₂) b p₀ = p₀ := by
    simp only [second, hb, hp₀, outer]
    by_cases h : x < n
    · simp only [h, decide_true, ite_true]; exact down_of_lt h
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]; exact up_of_ge (by omega)
  have hα0 : first (n := n) (d₁ := d₁) (d₂ := d₂) b p₀ ≠ p₀ := by
    simp only [first, hb, hp₀, outer]
    by_cases h : x < n
    · simp only [h, decide_true, ite_true]; exact up_ne h₁ (by omega)
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]; exact down_ne h₂ ⟨by omega, by omega⟩
  have hmove : ∀ q, Mid (n := n) q → first (n := n) (d₁ := d₁) (d₂ := d₂) b q ≠ q ∧
      second (n := n) (d₁ := d₁) (d₂ := d₂) b q ≠ q := by
    intro q hq
    unfold Mid at hq
    cases b
    · exact ⟨down_ne h₂ ⟨hq.1, by omega⟩, up_ne h₁ hq.2⟩
    · exact ⟨up_ne h₁ hq.2, down_ne h₂ ⟨hq.1, by omega⟩⟩
  -- the walk leaves the middle row within `n + 1` steps
  have hex : ∃ j, 1 ≤ j ∧ ¬ Mid (n := n) (w j) := by
    by_contra hcon
    have hall : ∀ k, 1 ≤ k → Mid (n := n) (w k) := fun k hk => by
      by_contra h; exact hcon ⟨k, hk, h⟩
    have hinj := fun i j (hij : i < j) (hj : j ≤ n + 1) =>
      walk_injective_of_start hα hβ hβ0 hα0 (N := n + 1) (fun k hk _ => hmove _ (hall k hk)) hij hj
    obtain ⟨a, ha, c, hc, hac, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.Icc 1 (n + 1)) (t := Finset.Ico n (2 * n)) (f := w) (by simp; omega)
      (fun k hk => by
        have := hall k (Finset.mem_Icc.1 hk).1
        unfold Mid at this; simp only [Finset.coe_Ico, Set.mem_Ico]; exact this)
    simp only [Finset.mem_Icc] at ha hc
    rcases Nat.lt_or_gt_of_ne hac with h | h
    · exact hinj a c h hc.2 heq
    · exact hinj c a h ha.2 heq.symm
  classical
  set j := Nat.find hex with hjdef
  have hj1 : 1 ≤ j := (Nat.find_spec hex).1
  have hjend : ¬ Mid (n := n) (w j) := (Nat.find_spec hex).2
  have hjmid : ∀ k, 1 ≤ k → k < j → Mid (n := n) (w k) := fun k hk hkj => by
    by_contra h; exact Nat.find_min hex hkj ⟨hk, h⟩
  have hinj : ∀ i k, i < k → k ≤ j → w i ≠ w k := fun i k hik hk =>
    walk_injective_of_start hα hβ hβ0 hα0 (N := j) (fun k hk hkj => hmove _ (hjmid k hk hkj)) hik hk
  have hjn : j ≤ n + 1 := by
    by_contra hcon
    obtain ⟨a, ha, c, hc, hac, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.Icc 1 (n + 1)) (t := Finset.Ico n (2 * n)) (f := w) (by simp; omega)
      (fun k hk => by
        have := hjmid k (Finset.mem_Icc.1 hk).1 (by have := (Finset.mem_Icc.1 hk).2; omega)
        unfold Mid at this; simp only [Finset.coe_Ico, Set.mem_Ico]; exact this)
    simp only [Finset.mem_Icc] at ha hc
    rcases Nat.lt_or_gt_of_ne hac with h | h
    · exact hinj a c h (by omega) heq
    · exact hinj c a h (by omega) heq.symm
  have hF : F (n := n) (d₁ := d₁) (d₂ := d₂) (2 * n + 1) b p₀ =
      TemperleyLiebAlgebras.follow n d₁ d₂ (2 * n + 1) b x := by
    simp only [F, hb, hp₀, outer]; by_cases h : x < n <;> simp [h]
  have hfollow : TemperleyLiebAlgebras.follow n d₁ d₂ (2 * n + 1) b x = sc (n := n) (w j) := by
    rw [← hF]; exact F_walk h₁ h₂ j (2 * n + 1) b p₀ hj1 (by omega) hv hjmid hjend
  have hwj3 : w j < 3 * n := W_lt3 h₁ h₂ b hp3 j
  have hwj : w j < n ∨ 2 * n ≤ w j := by unfold Mid at hjend; omega
  have hs2 : sc (n := n) (w j) < 2 * n := by unfold sc; split_ifs <;> omega
  have hos : outer n (sc (n := n) (w j)) = w j := by
    unfold outer sc; split_ifs <;> omega
  have houter_inj : ∀ a c, outer n a = outer n c → a = c := by
    intro a c h; unfold outer at h; split_ifs at h <;> omega
  have hfix : inv (first (n := n) (d₁ := d₁) (d₂ := d₂) b) (second (n := n) (d₁ := d₁) (d₂ := d₂) b)
      j (w j) = w j := by
    obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hprev : inv (first (n := n) (d₁ := d₁) (d₂ := d₂) b)
        (second (n := n) (d₁ := d₁) (d₂ := d₂) b) j' (w j) = w j' := by
      rw [hj']; exact inv_walk_succ hα hβ p₀ j'
    have hne : w j' ≠ w j := hinj j' j (by omega) le_rfl
    have hc := strand_eq_inv (n := n) (d₁ := d₁) (d₂ := d₂) b j'
    rw [← hj'] at hc
    rcases hwj with hlt | hge
    · have hd : down n d₂ (w j) = w j := down_of_lt hlt
      rcases hc.2 with h | h
      · exact absurd (by rw [← hprev, ← h, hd]) hne
      · rw [← h, hd]
    · have hu : up n d₁ (w j) = w j := up_of_ge hge
      rcases hc.1 with h | h
      · exact absurd (by rw [← hprev, ← h, hu]) hne
      · rw [← h, hu]
  have hstep : ∀ k, k ≤ j →
      (∃ i ≤ j, inv (first (n := n) (d₁ := d₁) (d₂ := d₂) b)
        (second (n := n) (d₁ := d₁) (d₂ := d₂) b) k (w k) = w i) ∧
      (∃ i ≤ j, inv (first (n := n) (d₁ := d₁) (d₂ := d₂) b)
        (second (n := n) (d₁ := d₁) (d₂ := d₂) b) (k + 1) (w k) = w i) := by
    intro k hk
    refine ⟨?_, ?_⟩
    · rcases Nat.lt_or_ge k j with h | h
      · exact ⟨k + 1, by omega, rfl⟩
      · have hkj : k = j := le_antisymm hk h
        exact ⟨j, le_rfl, by rw [hkj]; exact hfix⟩
    · rcases Nat.eq_zero_or_pos k with rfl | h
      · refine ⟨0, by omega, ?_⟩
        have : inv (first (n := n) (d₁ := d₁) (d₂ := d₂) b)
            (second (n := n) (d₁ := d₁) (d₂ := d₂) b) (0 + 1) = second (n := n) (d₁ := d₁) (d₂ := d₂) b := by simp [inv]
        rw [this]; exact hβ0
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        refine ⟨k', by omega, ?_⟩
        rw [inv_congr (k' := k') (by omega)]
        exact inv_walk_succ hα hβ p₀ k'
  have hclosed : ∀ g, (g = up n d₁ ∨ g = down n d₂) → ∀ q, (∃ k ≤ j, q = w k) →
      ∃ k ≤ j, g q = w k := by
    rintro g hg q ⟨k, hk, rfl⟩
    have hc := strand_eq_inv (n := n) (d₁ := d₁) (d₂ := d₂) b k
    obtain ⟨⟨i, hi, e1⟩, ⟨i2, hi2, e2⟩⟩ := hstep k hk
    rcases hg with rfl | rfl
    · rcases hc.1 with h | h
      · exact ⟨i, hi, by rw [h, e1]⟩
      · exact ⟨i2, hi2, by rw [h, e2]⟩
    · rcases hc.2 with h | h
      · exact ⟨i, hi, by rw [h, e1]⟩
      · exact ⟨i2, hi2, by rw [h, e2]⟩
  rw [hfollow]
  refine ⟨hs2, fun h => hinj 0 j hj1 le_rfl ?_, fun y hy => ⟨fun hc => ?_, fun h => ?_⟩⟩
  · rw [← hos, h]; rfl
  · obtain ⟨k, hk, hk'⟩ := conn3_closed h₁ h₂ (P := fun q => ∃ k ≤ j, q = w k)
      (fun q hq => hclosed _ (Or.inl rfl) q hq) (fun q hq => hclosed _ (Or.inr rfl) q hq)
      ⟨0, by omega, rfl⟩ hc
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact Or.inl (houter_inj _ _ hk')
    rcases Nat.lt_or_ge k j with hkj | hkj
    · have := hjmid k hk0 hkj
      rw [← hk'] at this
      unfold Mid outer at this; split_ifs at this <;> omega
    · have hkj' : k = j := le_antisymm hk hkj
      rw [hkj'] at hk'
      exact Or.inr (houter_inj _ _ (hk'.trans hos.symm))
  · rcases h with rfl | rfl
    · exact .refl
    · rw [hos]; exact conn3_W h₁ h₂ b hp3 j

theorem stack_getD {x : ℕ} (hx : x < 2 * n) :
    (TemperleyLiebAlgebras.stack n d₁ d₂).getD x 0 =
      TemperleyLiebAlgebras.follow n d₁ d₂ (2 * n + 1) (decide (x < n)) x := by
  unfold TemperleyLiebAlgebras.stack
  rw [List.getD_eq_getElem _ _ (by simpa using hx)]; simp

theorem length_stack : (TemperleyLiebAlgebras.stack n d₁ d₂).length = 2 * n := by
  simp [TemperleyLiebAlgebras.stack]

/-- Stacking two perfect matchings gives a perfect matching. -/
theorem stack_isMatching (h₁ : IsMatching n d₁) (h₂ : IsMatching n d₂) :
    IsMatching n (TemperleyLiebAlgebras.stack n d₁ d₂) := by
  intro x hx
  obtain ⟨hs, hne, hcls⟩ := follow_spec h₁ h₂ hx
  rw [stack_getD hx]
  refine ⟨hs, hne, ?_⟩
  rw [stack_getD hs]
  obtain ⟨-, -, hcls'⟩ := follow_spec h₁ h₂ hs
  have hc := (hcls _ hs).2 (Or.inr rfl)
  rcases (hcls' x hx).1 (conn3_symm hc) with h | h
  · exact absurd h.symm hne
  · exact h.symm

/-- The strands of the stacked matching are those of the stacking of the two matchings. -/
theorem mlayer_stack (h₁ : IsMatching n d₁) (h₂ : IsMatching n d₂) {x y : ℕ} (hx : x < 2 * n)
    (hy : y < 2 * n) :
    mlayer n (TemperleyLiebAlgebras.stack n d₁ d₂) x y ↔ comp n (mlayer n d₁) (mlayer n d₂) x y := by
  unfold comp
  rw [(follow_spec h₁ h₂ hx).2.2 y hy, mlayer, stack_getD hx]
  constructor
  · rintro (rfl | ⟨-, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨hx, rfl⟩

/-! ### Counting the closed loops -/

/-- `loopMin` in the coordinates of the three rows, at a middle point `p`. -/
def LM (f : ℕ) (b : Bool) (p m : ℕ) : Option ℕ := TemperleyLiebAlgebras.loopMin n d₁ d₂ f b (p - n) m

theorem loopMin_le : ∀ f b j m r, TemperleyLiebAlgebras.loopMin n d₁ d₂ f b j m = some r → r ≤ m := by
  intro f
  induction f with
  | zero => intro b j m r h; simp [TemperleyLiebAlgebras.loopMin] at h; omega
  | succ f ih =>
    intro b j m r h
    cases b <;>
    · simp only [TemperleyLiebAlgebras.loopMin] at h
      split_ifs at h
      exact (ih _ _ _ r h).trans (min_le_left _ _)

theorem LM_le {f : ℕ} {b : Bool} {p m r : ℕ} (h : LM (n := n) (d₁ := d₁) (d₂ := d₂) f b p m = some r) :
    r ≤ m := loopMin_le f b _ m r h

/-- The walk from a middle point stays in the middle row for `f` steps, never going below `m`,
exactly when `loopMin` returns `m`. -/
theorem LM_spec (h₁ : IsMatching n d₁) (h₂ : IsMatching n d₂) :
    ∀ f b p m, Mid (n := n) p →
      (LM (n := n) (d₁ := d₁) (d₂ := d₂) f b p m = some m ↔
        ∀ k, 1 ≤ k → k ≤ f → Mid (n := n) (W (n := n) (d₁ := d₁) (d₂ := d₂) b p k) ∧
          m ≤ W (n := n) (d₁ := d₁) (d₂ := d₂) b p k - n) := by
  intro f
  induction f with
  | zero => intro b p m _; simp [LM, TemperleyLiebAlgebras.loopMin]; intro k h h'; omega
  | succ f ih =>
    intro b p m hp
    unfold Mid at hp
    cases b with
    | true =>
      have hu := up_lt h₁ hp.2
      have hW1 : W (n := n) (d₁ := d₁) (d₂ := d₂) true p 1 = up n d₁ p := rfl
      have e : LM (n := n) (d₁ := d₁) (d₂ := d₂) (f + 1) true p m =
          if up n d₁ p < n then none
          else LM (n := n) (d₁ := d₁) (d₂ := d₂) f false (up n d₁ p) (min m (up n d₁ p - n)) := by
        simp only [LM, TemperleyLiebAlgebras.loopMin, up, hp.2, ite_true,
          show n + (p - n) = p by omega]
      rw [e]
      by_cases hlt : up n d₁ p < n
      · simp only [hlt, ite_true, reduceCtorEq, false_iff]
        intro h
        have := (h 1 le_rfl (by omega)).1
        rw [hW1] at this; unfold Mid at this; omega
      · simp only [hlt, ite_false]
        have hmid : Mid (n := n) (up n d₁ p) := ⟨by omega, hu⟩
        by_cases hm : m ≤ up n d₁ p - n
        · rw [min_eq_left hm, ih false _ m hmid]
          constructor
          · intro h k hk hkf
            rcases Nat.eq_or_lt_of_le hk with rfl | hk'
            · rw [hW1]; exact ⟨hmid, hm⟩
            · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
              rw [W_succ]; exact h k' (by omega) (by omega)
          · intro h k hk hkf
            have := h (k + 1) (by omega) (by omega)
            rwa [W_succ] at this
        · constructor
          · intro h
            have := LM_le h
            omega
          · intro h
            have := (h 1 le_rfl (by omega)).2
            rw [hW1] at this; omega
    | false =>
      have hd := down_mem h₂ (p := p) ⟨hp.1, by omega⟩
      have hW1 : W (n := n) (d₁ := d₁) (d₂ := d₂) false p 1 = down n d₂ p := rfl
      have hdp : down n d₂ p = n + d₂.getD (p - n) 0 := by
        simp only [down, show n ≤ p by omega, show p < 3 * n by omega, and_self, ite_true]
      have e : LM (n := n) (d₁ := d₁) (d₂ := d₂) (f + 1) false p m =
          if 2 * n ≤ down n d₂ p then none
          else LM (n := n) (d₁ := d₁) (d₂ := d₂) f true (down n d₂ p) (min m (down n d₂ p - n)) := by
        simp only [LM, TemperleyLiebAlgebras.loopMin, hdp]
        by_cases hz : n ≤ d₂.getD (p - n) 0
        · have : 2 * n ≤ n + d₂.getD (p - n) 0 := by omega
          simp only [hz, this, ite_true]
        · have : ¬ 2 * n ≤ n + d₂.getD (p - n) 0 := by omega
          simp only [hz, this, ite_false, Nat.add_sub_cancel_left]
      rw [e]
      by_cases hge : 2 * n ≤ down n d₂ p
      · simp only [hge, ite_true, reduceCtorEq, false_iff]
        intro h
        have := (h 1 le_rfl (by omega)).1
        rw [hW1] at this; unfold Mid at this; omega
      · simp only [hge, ite_false]
        have hmid : Mid (n := n) (down n d₂ p) := ⟨hd.1, by omega⟩
        by_cases hm : m ≤ down n d₂ p - n
        · rw [min_eq_left hm, ih true _ m hmid]
          constructor
          · intro h k hk hkf
            rcases Nat.eq_or_lt_of_le hk with rfl | hk'
            · rw [hW1]; exact ⟨hmid, hm⟩
            · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
              rw [W_succ]; exact h k' (by omega) (by omega)
          · intro h k hk hkf
            have := h (k + 1) (by omega) (by omega)
            rwa [W_succ] at this
        · constructor
          · intro h
            have := LM_le h
            omega
          · intro h
            have := (h 1 le_rfl (by omega)).2
            rw [hW1] at this; omega

/-- A walk from a middle point that stays in the middle row for `2n` steps is periodic, and its
points are all the points connected to its start. -/
theorem conn3_of_mid_walk (h₁ : IsMatching n d₁) (h₂ : IsMatching n d₂) {p : ℕ}
    (hall : ∀ k, k ≤ 2 * n → Mid (n := n) (W (n := n) (d₁ := d₁) (d₂ := d₂) true p k)) {q : ℕ}
    (hq : conn3 n (mlayer n d₁) (mlayer n d₂) p q) :
    ∃ k, k < 2 * n ∧ q = W (n := n) (d₁ := d₁) (d₂ := d₂) true p k := by
  set w := W (n := n) (d₁ := d₁) (d₂ := d₂) true p with hw
  have hα := first_first h₁ h₂ true
  have hβ := second_second h₁ h₂ true
  obtain ⟨a, ha, c, hc, hac, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (n + 1)) (t := Finset.Ico n (2 * n)) (f := w) (by simp; omega)
    (fun k hk => by
      have := hall k (by have := Finset.mem_range.1 hk; omega)
      unfold Mid at this; simp only [Finset.coe_Ico, Set.mem_Ico]; exact this)
  have hn : 1 ≤ n := by have := hall 0 (by omega); unfold Mid at this; omega
  obtain ⟨i, j, hij, hjn, hwij⟩ : ∃ i j, i < j ∧ j ≤ n ∧ w i = w j := by
    simp only [Finset.mem_range] at ha hc
    rcases Nat.lt_or_gt_of_ne hac with h | h
    · exact ⟨a, c, h, by omega, heq⟩
    · exact ⟨c, a, h, by omega, heq.symm⟩
  rcases walk_reflect hα hβ p j i hij hwij with ⟨k, hk, hfix⟩ | ⟨c, hc2, hcj, hceven, hcw, -⟩
  · exfalso
    have hm := hall k (by omega)
    unfold Mid at hm
    rcases inv_cases (n := n) (d₁ := d₁) (d₂ := d₂) true k with h | h <;> rw [h] at hfix
    · exact up_ne h₁ hm.2 hfix
    · exact down_ne h₂ ⟨hm.1, by omega⟩ hfix
  · have hstep : ∀ k, k < c →
        (∃ i < c, inv (first (n := n) (d₁ := d₁) (d₂ := d₂) true)
          (second (n := n) (d₁ := d₁) (d₂ := d₂) true) k (w k) = w i) ∧
        (∃ i < c, inv (first (n := n) (d₁ := d₁) (d₂ := d₂) true)
          (second (n := n) (d₁ := d₁) (d₂ := d₂) true) (k + 1) (w k) = w i) := by
      intro k hk
      refine ⟨?_, ?_⟩
      · rcases Nat.lt_or_ge (k + 1) c with h | h
        · exact ⟨k + 1, h, rfl⟩
        · refine ⟨0, by omega, ?_⟩
          have e : inv (first (n := n) (d₁ := d₁) (d₂ := d₂) true)
              (second (n := n) (d₁ := d₁) (d₂ := d₂) true) k (w k) = w (k + 1) := rfl
          rw [e, show k + 1 = c by omega]; exact hcw
      · rcases Nat.eq_zero_or_pos k with rfl | h
        · refine ⟨c - 1, by omega, ?_⟩
          have e0 : w 0 = w (c - 1 + 1) := by rw [Nat.sub_add_cancel (by omega)]; exact hcw.symm
          rw [Nat.zero_add, e0, inv_congr (k' := c - 1) (by omega)]
          exact inv_walk_succ hα hβ p (c - 1)
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          refine ⟨k', by omega, ?_⟩
          rw [inv_congr (k' := k') (by omega)]
          exact inv_walk_succ hα hβ p k'
    have hclosed : ∀ g, (g = up n d₁ ∨ g = down n d₂) → ∀ q, (∃ k < c, q = w k) →
        ∃ k < c, g q = w k := by
      rintro g hg q ⟨k, hk, rfl⟩
      have hc := strand_eq_inv (n := n) (d₁ := d₁) (d₂ := d₂) true k
      obtain ⟨⟨i, hi, e1⟩, ⟨i2, hi2, e2⟩⟩ := hstep k hk
      rcases hg with rfl | rfl
      · rcases hc.1 with h | h
        · exact ⟨i, hi, by rw [h, e1]⟩
        · exact ⟨i2, hi2, by rw [h, e2]⟩
      · rcases hc.2 with h | h
        · exact ⟨i, hi, by rw [h, e1]⟩
        · exact ⟨i2, hi2, by rw [h, e2]⟩
    obtain ⟨k, hk, rfl⟩ := conn3_closed h₁ h₂ (P := fun q => ∃ k < c, q = w k)
      (fun q hq => hclosed _ (Or.inl rfl) q hq) (fun q hq => hclosed _ (Or.inr rfl) q hq)
      ⟨0, by omega, rfl⟩ hq
    exact ⟨k, by omega, rfl⟩

open Classical in
/-- A middle point is counted by `loops` exactly when it is the least point of a component that
lies in the middle row. -/
theorem loopMin_iff (h₁ : IsMatching n d₁) (h₂ : IsMatching n d₂) {j : ℕ} (hj : j < n) :
    TemperleyLiebAlgebras.loopMin n d₁ d₂ (2 * n) true j j = some j ↔
      n + j ∈ minSet (conn3 n (mlayer n d₁) (mlayer n d₂))
        (window (conn3 n (mlayer n d₁) (mlayer n d₂)) n (2 * n) n (2 * n)) := by
  have hp : Mid (n := n) (n + j) := ⟨by omega, by omega⟩
  have e : TemperleyLiebAlgebras.loopMin n d₁ d₂ (2 * n) true j j =
      LM (n := n) (d₁ := d₁) (d₂ := d₂) (2 * n) true (n + j) j := by simp [LM]
  rw [e, LM_spec h₁ h₂ _ _ _ _ hp, mem_minSet, mem_window]
  have hp3 : n + j < 3 * n := by omega
  constructor
  · intro h
    have hall : ∀ k, k ≤ 2 * n → Mid (n := n) (W (n := n) (d₁ := d₁) (d₂ := d₂) true (n + j) k) := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact hp
      · exact (h k hk0 hk).1
    refine ⟨⟨⟨by omega, by omega⟩, fun q hq => ?_⟩, fun q _ hq => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := conn3_of_mid_walk h₁ h₂ hall hq
      exact hall k (by omega)
    · obtain ⟨k, hk, rfl⟩ := conn3_of_mid_walk h₁ h₂ hall hq
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact le_rfl
      · have := h k hk0 (by omega)
        unfold Mid at this; omega
  · rintro ⟨⟨-, hcls⟩, hmin⟩ k hk hkf
    have hc := conn3_W h₁ h₂ true hp3 k
    have hmk := hcls _ hc
    refine ⟨hmk, ?_⟩
    have := hmin _ (mem_window.2 ⟨hmk, fun r hr => hcls r (hc.trans hr)⟩) hc
    omega

/-- Stacking two matchings, the number of closed loops is `κ`. -/
theorem loops_eq_kappa (h₁ : IsMatching n d₁) (h₂ : IsMatching n d₂) :
    TemperleyLiebAlgebras.loops n d₁ d₂ = kappa n (mlayer n d₁) (mlayer n d₂) := by
  unfold TemperleyLiebAlgebras.loops kappa numMin
  rw [length_filter_range]
  have himg : ((Finset.range n).filter fun j =>
      decide (TemperleyLiebAlgebras.loopMin n d₁ d₂ (2 * n) true j j = some j) = true).image
        (n + ·) =
      minSet (conn3 n (mlayer n d₁) (mlayer n d₂))
        (window (conn3 n (mlayer n d₁) (mlayer n d₂)) n (2 * n) n (2 * n)) := by
    ext p
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq] at hj
      exact (loopMin_iff h₁ h₂ hj.1).1 hj.2
    · intro hp
      have hpw := (mem_window.1 (mem_minSet.1 hp).1).1
      refine ⟨p - n, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
      refine ⟨by omega, (loopMin_iff h₁ h₂ (by omega)).2 ?_⟩
      rwa [show n + (p - n) = p by omega]
  rw [← himg, Finset.card_image_of_injective _ (add_right_injective n)]

end Matching

/-! ### The perfect matchings -/

/-- The partner of `x` in the matching given by the list of pairs `m`, or `x` itself. -/
def pf (m : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  match m.find? (fun e => decide (e.1 = x ∨ e.2 = x)) with
  | some e => if e.1 = x then e.2 else e.1
  | none => x

theorem partnerList_eq (k : ℕ) (m : List (ℕ × ℕ)) :
    BrauerAlgebras.partnerList k m = (List.range k).map (pf m) := rfl

theorem pf_cons (e : ℕ × ℕ) (m : List (ℕ × ℕ)) (x : ℕ) :
    pf (e :: m) x = if e.1 = x ∨ e.2 = x then (if e.1 = x then e.2 else e.1) else pf m x := by
  by_cases h : e.1 = x ∨ e.2 = x
  · simp [pf, h]
  · simp [pf, h]

theorem mem_eraseIdx_of_nodup {l : List ℕ} (hl : l.Nodup) {i : ℕ} (hi : i < l.length) {x : ℕ} :
    x ∈ l.eraseIdx i ↔ x ∈ l ∧ x ≠ l[i] := by
  rw [← hl.erase_getElem i hi, hl.mem_erase_iff, and_comm]

theorem mem_matchingsAux_cons {f p : ℕ} {rest : List ℕ} {m : List (ℕ × ℕ)} :
    m ∈ BrauerAlgebras.matchingsAux (f + 1) (p :: rest) ↔
      ∃ i, ∃ hi : i < rest.length, ∃ m', m' ∈ BrauerAlgebras.matchingsAux f (rest.eraseIdx i) ∧
        m = (p, rest[i]) :: m' := by
  simp only [BrauerAlgebras.matchingsAux, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, m', hm', rfl⟩
    exact ⟨i, hi, m', hm', by rw [List.getD_eq_getElem _ _ hi]⟩
  · rintro ⟨i, hi, m', hm', rfl⟩
    exact ⟨i, hi, m', hm', by rw [List.getD_eq_getElem _ _ hi]⟩

/-- Every list of pairs that `matchingsAux` produces matches the points of `l` perfectly. -/
theorem pf_spec : ∀ f (l : List ℕ) m, l.Nodup → m ∈ BrauerAlgebras.matchingsAux f l →
    ∀ x ∈ l, pf m x ∈ l ∧ pf m x ≠ x ∧ pf m (pf m x) = x := by
  intro f
  induction f with
  | zero =>
    intro l m _ hm x hx
    cases l with
    | nil => simp at hx
    | cons _ _ => simp [BrauerAlgebras.matchingsAux] at hm
  | succ f ih =>
    intro l m hl hm x hx
    cases l with
    | nil => simp at hx
    | cons p rest =>
      obtain ⟨i, hi, m', hm', rfl⟩ := mem_matchingsAux_cons.1 hm
      rw [List.nodup_cons] at hl
      have hq : rest[i] ∈ rest := List.getElem_mem hi
      have hpq : p ≠ rest[i] := fun h => hl.1 (h ▸ hq)
      have hm'spec := ih _ m' (hl.2.eraseIdx i) hm'
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [pf_cons]; simp only [true_or, ite_true]
        refine ⟨List.mem_cons_of_mem _ hq, hpq.symm, ?_⟩
        rw [pf_cons]; simp [hpq]
      · by_cases hxq : x = rest[i]
        · subst hxq
          rw [pf_cons]; simp only [or_true, ite_true, hpq, ite_false]
          refine ⟨List.mem_cons_self, hpq, ?_⟩
          rw [pf_cons]; simp
        · have hx' : x ∈ rest.eraseIdx i := (mem_eraseIdx_of_nodup hl.2 hi).2 ⟨hx, hxq⟩
          have hpx : p ≠ x := fun h => hl.1 (h ▸ hx)
          obtain ⟨h1, h2, h3⟩ := hm'spec x hx'
          have h1' := (mem_eraseIdx_of_nodup hl.2 hi).1 h1
          have hpy : p ≠ pf m' x := fun h => hl.1 (h ▸ h1'.1)
          rw [pf_cons]
          simp only [hpx, Ne.symm hxq, or_self, ite_false]
          refine ⟨List.mem_cons_of_mem _ h1'.1, h2, ?_⟩
          rw [pf_cons]
          simp only [hpy, Ne.symm h1'.2, or_self, ite_false]
          exact h3

/-- Every perfect matching of the points of `l` is produced by `matchingsAux`. -/
theorem exists_matchingsAux : ∀ f (l : List ℕ), l.Nodup → l.length ≤ 2 * f → ∀ g : ℕ → ℕ,
    (∀ x ∈ l, g x ∈ l ∧ g x ≠ x ∧ g (g x) = x) →
    ∃ m ∈ BrauerAlgebras.matchingsAux f l, ∀ x ∈ l, pf m x = g x := by
  intro f
  induction f with
  | zero =>
    intro l _ hlen g _
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], by simp [BrauerAlgebras.matchingsAux], by simp⟩
  | succ f ih =>
    intro l hl hlen g hg
    cases l with
    | nil => exact ⟨[], by simp [BrauerAlgebras.matchingsAux], by simp⟩
    | cons p rest =>
      rw [List.nodup_cons] at hl
      obtain ⟨hgp, hgp', hgg⟩ := hg p List.mem_cons_self
      have hq : g p ∈ rest := by
        rcases List.mem_cons.1 hgp with h | h
        · exact absurd h hgp'
        · exact h
      set i := rest.idxOf (g p)
      have hi : i < rest.length := List.idxOf_lt_length_of_mem hq
      have hri : rest[i] = g p := List.getElem_idxOf hi
      have hlen' : (rest.eraseIdx i).length ≤ 2 * f := by
        rw [List.length_eraseIdx_of_lt hi]; simp at hlen; omega
      obtain ⟨m', hm', hpf⟩ := ih (rest.eraseIdx i) (hl.2.eraseIdx i) hlen' g (by
        intro x hx
        obtain ⟨hxr, hxq⟩ := (mem_eraseIdx_of_nodup hl.2 hi).1 hx
        obtain ⟨h1, h2, h3⟩ := hg x (List.mem_cons_of_mem _ hxr)
        refine ⟨(mem_eraseIdx_of_nodup hl.2 hi).2 ⟨?_, ?_⟩, h2, h3⟩
        · rcases List.mem_cons.1 h1 with h | h
          · exfalso; apply hxq; rw [hri, ← h, h3]
          · exact h
        · intro h; rw [hri] at h
          apply hl.1
          have : x = p := by rw [← h3, h, hgg]
          rw [← this]; exact hxr)
      refine ⟨(p, rest[i]) :: m', mem_matchingsAux_cons.2 ⟨i, hi, m', hm', rfl⟩, fun x hx => ?_⟩
      have hpq : p ≠ rest[i] := fun h => hl.1 (h ▸ List.getElem_mem hi)
      rw [pf_cons]
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [hri]
      · by_cases hxq : x = rest[i]
        · subst hxq; simp only [or_true, ite_true, hpq, ite_false]; rw [hri, hgg]
        · have hpx : p ≠ x := fun h => hl.1 (h ▸ hx)
          simp only [hpx, Ne.symm hxq, or_self, ite_false]
          exact hpf x ((mem_eraseIdx_of_nodup hl.2 hi).2 ⟨hx, hxq⟩)

/-- Two lists of pairs produced by `matchingsAux` with the same partners are equal. -/
theorem matchingsAux_inj : ∀ f (l : List ℕ) m₁ m₂, l.Nodup →
    m₁ ∈ BrauerAlgebras.matchingsAux f l → m₂ ∈ BrauerAlgebras.matchingsAux f l →
    (∀ x ∈ l, pf m₁ x = pf m₂ x) → m₁ = m₂ := by
  intro f
  induction f with
  | zero =>
    intro l m₁ m₂ _ h₁ h₂ _
    cases l with
    | nil => simp [BrauerAlgebras.matchingsAux] at h₁ h₂; rw [h₁, h₂]
    | cons _ _ => simp [BrauerAlgebras.matchingsAux] at h₁
  | succ f ih =>
    intro l m₁ m₂ hl h₁ h₂ heq
    cases l with
    | nil => simp [BrauerAlgebras.matchingsAux] at h₁ h₂; rw [h₁, h₂]
    | cons p rest =>
      obtain ⟨i, hi, m₁', hm₁, rfl⟩ := mem_matchingsAux_cons.1 h₁
      obtain ⟨i', hi', m₂', hm₂, rfl⟩ := mem_matchingsAux_cons.1 h₂
      rw [List.nodup_cons] at hl
      have hp := heq p List.mem_cons_self
      rw [pf_cons, pf_cons] at hp
      simp only [true_or, ite_true] at hp
      have hii : i = i' := (hl.2.getElem_inj_iff).1 hp
      subst hii
      rw [ih _ m₁' m₂' (hl.2.eraseIdx i) hm₁ hm₂ fun x hx => ?_]
      obtain ⟨hxr, hxq⟩ := (mem_eraseIdx_of_nodup hl.2 hi).1 hx
      have hpx : p ≠ x := fun h => hl.1 (h ▸ hxr)
      have := heq x (List.mem_cons_of_mem _ hxr)
      rw [pf_cons, pf_cons] at this
      simpa only [hpx, Ne.symm hxq, or_self, ite_false] using this

theorem nodup_matchingsAux : ∀ f (l : List ℕ), l.Nodup → (BrauerAlgebras.matchingsAux f l).Nodup := by
  intro f
  induction f with
  | zero => intro l _; cases l <;> simp [BrauerAlgebras.matchingsAux]
  | succ f ih =>
    intro l hl
    cases l with
    | nil => simp [BrauerAlgebras.matchingsAux]
    | cons p rest =>
      rw [List.nodup_cons] at hl
      simp only [BrauerAlgebras.matchingsAux]
      refine List.nodup_flatMap.2 ⟨fun i _ => (ih _ (hl.2.eraseIdx i)).map List.cons_injective, ?_⟩
      refine List.nodup_range.pairwise_of_forall_ne fun i hi i' hi' hne => ?_
      show List.Disjoint _ _
      rw [List.disjoint_left]
      intro m h h'
      simp only [List.mem_map] at h h'
      obtain ⟨m₁, -, rfl⟩ := h
      obtain ⟨m₂, -, h⟩ := h'
      have := (List.cons.inj h).1
      rw [List.mem_range] at hi hi'
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at this
      exact hne ((hl.2.getElem_inj_iff).1 (Prod.mk.inj this).2).symm

/-- The Brauer diagrams are exactly the lists of partners of the perfect matchings of
`0, …, 2n - 1`. -/
theorem mem_diagrams {d : List ℕ} :
    d ∈ BrauerAlgebras.diagrams n ↔ d.length = 2 * n ∧ IsMatching n d := by
  unfold BrauerAlgebras.diagrams
  rw [List.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨by simp [partnerList_eq], fun x hx => ?_⟩
    have hgx : ∀ y, y < 2 * n → (BrauerAlgebras.partnerList (2 * n) m).getD y 0 = pf m y := by
      intro y hy
      rw [partnerList_eq, List.getD_eq_getElem _ _ (by simpa using hy)]; simp
    have hs := pf_spec n (List.range (2 * n)) m List.nodup_range hm x (List.mem_range.2 hx)
    rw [List.mem_range] at hs
    rw [hgx x hx, hgx _ hs.1]
    exact hs
  · rintro ⟨hlen, hd⟩
    obtain ⟨m, hm, hpf⟩ := exists_matchingsAux n (List.range (2 * n)) List.nodup_range
      (by simp) (fun x => d.getD x 0) (fun x hx => by
        rw [List.mem_range] at hx ⊢; exact ⟨(hd x hx).1, (hd x hx).2.1, (hd x hx).2.2⟩)
    refine ⟨m, hm, List.ext_getElem (by simp [partnerList_eq, hlen]) fun i h1 h2 => ?_⟩
    simp only [partnerList_eq, List.getElem_map, List.getElem_range]
    rw [hpf i (List.mem_range.2 (by simpa [partnerList_eq] using h1)), List.getD_eq_getElem _ _ h2]

theorem nodup_diagrams : (BrauerAlgebras.diagrams n).Nodup := by
  unfold BrauerAlgebras.diagrams
  refine List.Nodup.map_on (fun m₁ h₁ m₂ h₂ h => ?_) (nodup_matchingsAux n _ List.nodup_range)
  refine matchingsAux_inj n _ m₁ m₂ List.nodup_range h₁ h₂ fun x hx => ?_
  have := congrArg (fun l => l.getD x 0) h
  simp only [partnerList_eq] at this
  rw [List.mem_range] at hx
  rwa [List.getD_eq_getElem _ _ (by simpa using hx), List.getD_eq_getElem _ _ (by simpa using hx),
    List.getElem_map, List.getElem_map, List.getElem_range] at this

/-! ### Associativity and the identity -/

open Nat in
theorem length_diagrams' : (BrauerAlgebras.diagrams n).length = (2 * n - 1)‼ :=
  BrauerAlgebras.length_diagrams n

theorem mlayer_isEquivOn {d : List ℕ} (hd : IsMatching n d) : IsEquivOn (n := n) (mlayer n d) := by
  refine ⟨fun p _ => Or.inl rfl, fun p q h => ?_, fun p q r h h' => ?_⟩
  · rcases h with rfl | ⟨hp, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨(hd p hp).1, (hd p hp).2.2.symm⟩
  · rcases h with rfl | ⟨hp, rfl⟩
    · exact h'
    · rcases h' with rfl | ⟨-, rfl⟩
      · exact Or.inr ⟨hp, rfl⟩
      · exact Or.inl (hd p hp).2.2.symm

/-- Two perfect matchings with the same strands are equal. -/
theorem eq_of_mlayer_iff {d d' : List ℕ} (hd : d ∈ BrauerAlgebras.diagrams n)
    (hd' : d' ∈ BrauerAlgebras.diagrams n)
    (h : ∀ x y, x < 2 * n → y < 2 * n → (mlayer n d x y ↔ mlayer n d' x y)) : d = d' := by
  obtain ⟨hl, hm⟩ := mem_diagrams.1 hd
  obtain ⟨hl', hm'⟩ := mem_diagrams.1 hd'
  refine List.ext_getElem (hl.trans hl'.symm) fun i h1 h2 => ?_
  have hi : i < 2 * n := hl ▸ h1
  rcases (h i (d.getD i 0) hi (hm i hi).1).1 (Or.inr ⟨hi, rfl⟩) with h0 | ⟨-, h0⟩
  · exact absurd h0.symm (hm i hi).2.1
  · rw [← List.getD_eq_getElem d 0 h1, ← List.getD_eq_getElem d' 0 h2]; exact h0

theorem stack_mem {A B : List ℕ} (hA : A ∈ BrauerAlgebras.diagrams n)
    (hB : B ∈ BrauerAlgebras.diagrams n) :
    TemperleyLiebAlgebras.stack n A B ∈ BrauerAlgebras.diagrams n :=
  mem_diagrams.2 ⟨length_stack, stack_isMatching (mem_diagrams.1 hA).2 (mem_diagrams.1 hB).2⟩

/-- Stacking Brauer diagrams is associative. -/
theorem stack_assoc {A B C : List ℕ} (hA : A ∈ BrauerAlgebras.diagrams n)
    (hB : B ∈ BrauerAlgebras.diagrams n) (hC : C ∈ BrauerAlgebras.diagrams n) :
    TemperleyLiebAlgebras.stack n (TemperleyLiebAlgebras.stack n A B) C =
      TemperleyLiebAlgebras.stack n A (TemperleyLiebAlgebras.stack n B C) := by
  have mA := (mem_diagrams.1 hA).2
  have mB := (mem_diagrams.1 hB).2
  have mC := (mem_diagrams.1 hC).2
  have mAB := (mem_diagrams.1 (stack_mem hA hB)).2
  have mBC := (mem_diagrams.1 (stack_mem hB hC)).2
  refine eq_of_mlayer_iff (stack_mem (stack_mem hA hB) hC) (stack_mem hA (stack_mem hB hC))
    fun x y hx hy => ?_
  rw [mlayer_stack mAB mC hx hy, mlayer_stack mA mBC hx hy,
    comp_congr (L₁' := comp n (mlayer n A) (mlayer n B)) (L₂' := mlayer n C)
      (fun _ _ hx hy => mlayer_stack mA mB hx hy) (fun _ _ _ _ => Iff.rfl),
    comp_congr (L₁' := mlayer n A) (L₂' := comp n (mlayer n B) (mlayer n C))
      (fun _ _ _ _ => Iff.rfl) (fun _ _ hx hy => mlayer_stack mB mC hx hy)]
  exact comp_assoc _ _ _ hx hy

/-- The numbers of closed loops satisfy the cocycle law. -/
theorem loops_cocycle {A B C : List ℕ} (hA : A ∈ BrauerAlgebras.diagrams n)
    (hB : B ∈ BrauerAlgebras.diagrams n) (hC : C ∈ BrauerAlgebras.diagrams n) :
    TemperleyLiebAlgebras.loops n A B +
        TemperleyLiebAlgebras.loops n (TemperleyLiebAlgebras.stack n A B) C =
      TemperleyLiebAlgebras.loops n B C +
        TemperleyLiebAlgebras.loops n A (TemperleyLiebAlgebras.stack n B C) := by
  have mA := (mem_diagrams.1 hA).2
  have mB := (mem_diagrams.1 hB).2
  have mC := (mem_diagrams.1 hC).2
  have mAB := (mem_diagrams.1 (stack_mem hA hB)).2
  have mBC := (mem_diagrams.1 (stack_mem hB hC)).2
  rw [loops_eq_kappa mA mB, loops_eq_kappa mAB mC, loops_eq_kappa mB mC, loops_eq_kappa mA mBC,
    kappa_congr (L₁' := comp n (mlayer n A) (mlayer n B)) (L₂' := mlayer n C)
      (fun _ _ hx hy => mlayer_stack mA mB hx hy) (fun _ _ _ _ => Iff.rfl),
    kappa_congr (L₁' := mlayer n A) (L₂' := comp n (mlayer n B) (mlayer n C))
      (fun _ _ _ _ => Iff.rfl) (fun _ _ hx hy => mlayer_stack mB mC hx hy)]
  exact kappa_cocycle _ _ _

variable (n) in
/-- The identity Brauer diagram, which matches each top point `i` with the bottom point `n + i`. -/
def idM : List ℕ := (List.range n).map (· + n) ++ List.range n

theorem idM_getD {x : ℕ} (hx : x < 2 * n) : (idM n).getD x 0 = if x < n then x + n else x - n := by
  unfold idM
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h)]
    simp
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_map, List.length_range,
      List.getD_eq_getElem _ _ (by simp; omega)]
    simp

theorem idM_mem : idM n ∈ BrauerAlgebras.diagrams n := by
  refine mem_diagrams.2 ⟨by simp [idM]; omega, fun x hx => ?_⟩
  rw [idM_getD hx]
  split_ifs with h
  · rw [idM_getD (by omega)]; simp only [show ¬ x + n < n by omega, ite_false]; omega
  · rw [idM_getD (by omega)]; simp only [show x - n < n by omega, ite_true]; omega

theorem idM_isIdentity : IsIdentity (n := n) (mlayer n (idM n)) := by
  intro p q hp hq
  simp only [DiagramStacking.Sym, mlayer, idM_getD hp, idM_getD hq]
  constructor
  · rintro ((h | ⟨-, h⟩) | (h | ⟨-, h⟩)) <;> (try split_ifs at h) <;> omega
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨hp, by split_ifs <;> omega⟩)
    · exact Or.inr (Or.inr ⟨hq, by split_ifs <;> omega⟩)

theorem stack_idM_left {A : List ℕ} (hA : A ∈ BrauerAlgebras.diagrams n) :
    TemperleyLiebAlgebras.stack n (idM n) A = A :=
  eq_of_mlayer_iff (stack_mem idM_mem hA) hA fun x y hx hy => by
    rw [mlayer_stack (mem_diagrams.1 idM_mem).2 (mem_diagrams.1 hA).2 hx hy]
    exact comp_id_left idM_isIdentity (mlayer_isEquivOn (mem_diagrams.1 hA).2) hx hy

theorem stack_idM_right {A : List ℕ} (hA : A ∈ BrauerAlgebras.diagrams n) :
    TemperleyLiebAlgebras.stack n A (idM n) = A :=
  eq_of_mlayer_iff (stack_mem hA idM_mem) hA fun x y hx hy => by
    rw [mlayer_stack (mem_diagrams.1 hA).2 (mem_diagrams.1 idM_mem).2 hx hy]
    exact comp_id_right idM_isIdentity (mlayer_isEquivOn (mem_diagrams.1 hA).2) hx hy

theorem loops_idM_left {A : List ℕ} (hA : A ∈ BrauerAlgebras.diagrams n) :
    TemperleyLiebAlgebras.loops n (idM n) A = 0 := by
  rw [loops_eq_kappa (mem_diagrams.1 idM_mem).2 (mem_diagrams.1 hA).2]
  exact kappa_id_left idM_isIdentity

theorem loops_idM_right {A : List ℕ} (hA : A ∈ BrauerAlgebras.diagrams n) :
    TemperleyLiebAlgebras.loops n A (idM n) = 0 := by
  rw [loops_eq_kappa (mem_diagrams.1 hA).2 (mem_diagrams.1 idM_mem).2]
  exact kappa_id_right idM_isIdentity

theorem diagram_idxOf {d : List ℕ} (hd : d ∈ BrauerAlgebras.diagrams n) :
    BrauerAlgebras.diagram n ((BrauerAlgebras.diagrams n).idxOf d) = d := by
  unfold BrauerAlgebras.diagram
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hd), List.getElem_idxOf]

theorem diagram_mem {a : ℕ} (ha : a < (BrauerAlgebras.diagrams n).length) :
    BrauerAlgebras.diagram n a ∈ BrauerAlgebras.diagrams n := by
  unfold BrauerAlgebras.diagram; rw [List.getD_eq_getElem _ _ ha]; exact List.getElem_mem ha

theorem idxOf_diagram {a : ℕ} (ha : a < (BrauerAlgebras.diagrams n).length) :
    (BrauerAlgebras.diagrams n).idxOf (BrauerAlgebras.diagram n a) = a := by
  unfold BrauerAlgebras.diagram; rw [List.getD_eq_getElem _ _ ha]
  exact nodup_diagrams.idxOf_getElem a ha

theorem diagram_inj {a b : ℕ} (ha : a < (BrauerAlgebras.diagrams n).length)
    (hb : b < (BrauerAlgebras.diagrams n).length)
    (h : BrauerAlgebras.diagram n a = BrauerAlgebras.diagram n b) : a = b := by
  rw [← idxOf_diagram ha, ← idxOf_diagram hb, h]

open DiagramAlgebras in
/-- The Brauer algebra `B_n(δ)` is associative for every `n`, every field `F`, and every `δ ∈ F`:
stacking perfect matchings is associative, and the numbers of closed loops satisfy
`κ(d₁, d₂) + κ(d₁ ∘ d₂, d₃) = κ(d₂, d₃) + κ(d₁, d₂ ∘ d₃)`. -/
theorem isAssociative (n : ℕ) (F : Type*) [Field F] (δ : F) :
    IsAssociative (BrauerAlgebras n F δ) := by
  have hl := length_diagrams' (n := n)
  refine isAssociative_of_diagramTable δ (BrauerAlgebras.diagram n) (TemperleyLiebAlgebras.stack n)
    (TemperleyLiebAlgebras.loops n)
    (fun a b => (BrauerAlgebras.diagrams n).idxOf
      (TemperleyLiebAlgebras.stack n (BrauerAlgebras.diagram n a) (BrauerAlgebras.diagram n b)))
    (fun a b => TemperleyLiebAlgebras.loops n (BrauerAlgebras.diagram n a) (BrauerAlgebras.diagram n b))
    (fun a b c => rfl)
    (fun a ha b hb => ⟨(diagram_idxOf (stack_mem (diagram_mem (hl ▸ ha))
      (diagram_mem (hl ▸ hb)))).symm, rfl, hl ▸ List.idxOf_lt_length_of_mem
        (stack_mem (diagram_mem (hl ▸ ha)) (diagram_mem (hl ▸ hb)))⟩)
    (fun a ha b hb h => diagram_inj (by rwa [hl]) (by rwa [hl]) h)
    (fun a ha b hb c hc => ?_)
  have hA := diagram_mem (n := n) (hl ▸ ha)
  have hB := diagram_mem (n := n) (hl ▸ hb)
  have hC := diagram_mem (n := n) (hl ▸ hc)
  simp only [diagram_idxOf (stack_mem hA hB), diagram_idxOf (stack_mem hB hC)]
  exact ⟨by rw [stack_assoc hA hB hC], loops_cocycle hA hB hC⟩

open DiagramAlgebras in
/-- The Brauer algebra `B_n(δ)` is unital for every `n`, every field `F`, and every `δ ∈ F`: the
diagram that matches each top point with the bottom point below it is the identity. -/
theorem isUnital (n : ℕ) (F : Type*) [Field F] (δ : F) :
    Properties.IsUnital (BrauerAlgebras n F δ) := by
  have hl := length_diagrams' (n := n)
  refine isUnital_of_diagramTable δ (BrauerAlgebras.diagram n) (TemperleyLiebAlgebras.stack n)
    (TemperleyLiebAlgebras.loops n)
    (fun a b => (BrauerAlgebras.diagrams n).idxOf
      (TemperleyLiebAlgebras.stack n (BrauerAlgebras.diagram n a) (BrauerAlgebras.diagram n b)))
    (fun a b => TemperleyLiebAlgebras.loops n (BrauerAlgebras.diagram n a) (BrauerAlgebras.diagram n b))
    (fun a b c => rfl)
    (fun a ha b hb => ⟨(diagram_idxOf (stack_mem (diagram_mem (hl ▸ ha))
      (diagram_mem (hl ▸ hb)))).symm, rfl, hl ▸ List.idxOf_lt_length_of_mem
        (stack_mem (diagram_mem (hl ▸ ha)) (diagram_mem (hl ▸ hb)))⟩)
    (fun a ha b hb h => diagram_inj (by rwa [hl]) (by rwa [hl]) h)
    ((BrauerAlgebras.diagrams n).idxOf (idM n)) (hl ▸ List.idxOf_lt_length_of_mem idM_mem)
    (fun a ha => ?_)
  have hA := diagram_mem (n := n) (hl ▸ ha)
  rw [diagram_idxOf idM_mem, stack_idM_left hA, stack_idM_right hA, idxOf_diagram (hl ▸ ha)]
  exact ⟨rfl, rfl, loops_idM_left hA, loops_idM_right hA⟩

end Catalogue.Properties.BrauerAlgebraStacking
