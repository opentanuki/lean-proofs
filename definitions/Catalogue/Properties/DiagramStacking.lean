import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-! Stacking diagrams on `n` strands, with each diagram given by a relation on its points.

A diagram on `n` strands has the top points `0, …, n - 1` and the bottom points `n, …, 2n - 1`;
here it is given by a relation `L` on these points, which links two points when they lie in a
common block (a strand of a matching, or a block of a set partition). Placing `L₁` above `L₂` gives
the three rows `0, …, 3n - 1`: the top row of `L₁`, the middle row (the bottom row of `L₁` and the
top row of `L₂`), and the bottom row of `L₂`. Two points are connected when a chain of links of
`L₁` (on the points `0, …, 2n - 1`) and of `L₂` (on the points `n, …, 3n - 1`, shifted by `n`)
joins them (`conn3`). The stacked diagram `comp L₁ L₂` links two outer points when they are
connected, and `kappa L₁ L₂` is the number of connected components that lie in the middle row.

The main results are the associativity of stacking, `comp (comp L₁ L₂) L₃ = comp L₁ (comp L₂ L₃)`
on the points `0, …, 2n - 1` (`comp_assoc`), and the cocycle law
`κ(L₁, L₂) + κ(L₁ ∘ L₂, L₃) = κ(L₂, L₃) + κ(L₁, L₂ ∘ L₃)` (`kappa_cocycle`), both through the
four-row picture of `L₁`, `L₂`, `L₃` (`conn4`): a component of the stacked picture of `L₁ ∘ L₂` and
`L₃` is a component of the four-row picture with its second row deleted (`conn3_comp_left`), and
similarly for `L₁` and `L₂ ∘ L₃` (`conn3_comp_right`). The identity diagram, which joins each top
point `i` to the bottom point `n + i`, is a two-sided identity for every equivalence relation
(`comp_id_left`, `comp_id_right`), and stacking it forms no component in the middle row
(`kappa_id_left`, `kappa_id_right`). -/

namespace Catalogue.Properties.DiagramStacking

open Relation Finset

/-! ### Chains of a symmetric relation -/

/-- The symmetric closure of a relation. -/
def Sym (L : ℕ → ℕ → Prop) (p q : ℕ) : Prop := L p q ∨ L q p

theorem Sym.symm {L : ℕ → ℕ → Prop} {p q : ℕ} (h : Sym L p q) : Sym L q p := Or.symm h

/-- A chain of a symmetric relation can be reversed. -/
theorem rtg_symm {r : ℕ → ℕ → Prop} (hr : ∀ a b, r a b → r b a) {a b : ℕ}
    (h : ReflTransGen r a b) : ReflTransGen r b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ReflTransGen.head (hr _ _ hbc) ih

/-- A chain whose links stay below a bound `B` once started below it, or are constant. -/
theorem rtg_bound {r : ℕ → ℕ → Prop} {B : ℕ} (hr : ∀ a b, r a b → a < B ∧ b < B) {a b : ℕ}
    (h : ReflTransGen r a b) : a = b ∨ (a < B ∧ b < B) := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    rcases ih with rfl | ⟨ha, -⟩
    · exact Or.inr (hr _ _ hbc)
    · exact Or.inr ⟨ha, (hr _ _ hbc).2⟩

/-- A chain whose links stay at least `B` once started there, or are constant. -/
theorem rtg_bound_ge {r : ℕ → ℕ → Prop} {B : ℕ} (hr : ∀ a b, r a b → B ≤ a ∧ B ≤ b) {a b : ℕ}
    (h : ReflTransGen r a b) : a = b ∨ (B ≤ a ∧ B ≤ b) := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    rcases ih with rfl | ⟨ha, -⟩
    · exact Or.inr (hr _ _ hbc)
    · exact Or.inr ⟨ha, (hr _ _ hbc).2⟩

/-- Deleting a set of points from a picture: if the links of `R₂` join only points of `K`, then two
points of `K` connected by links of `R₁` and `R₂` are connected by links of `R₂` and by chains of
`R₁` between points of `K`. -/
theorem retract {R₁ R₂ : ℕ → ℕ → Prop} (K : ℕ → Prop) (h₂ : ∀ a b, R₂ a b → K a ∧ K b)
    {u v : ℕ} (hu : K u) (huv : ReflTransGen (fun a b => R₁ a b ∨ R₂ a b) u v) (hv : K v) :
    ReflTransGen (fun a b => (K a ∧ K b ∧ ReflTransGen R₁ a b) ∨ R₂ a b) u v := by
  have key : ∀ w, ReflTransGen (fun a b => R₁ a b ∨ R₂ a b) u w →
      (K w ∧ ReflTransGen (fun a b => (K a ∧ K b ∧ ReflTransGen R₁ a b) ∨ R₂ a b) u w) ∨
      (¬ K w ∧ ∃ s, K s ∧ ReflTransGen R₁ s w ∧
        ReflTransGen (fun a b => (K a ∧ K b ∧ ReflTransGen R₁ a b) ∨ R₂ a b) u s) := by
    intro w hw
    induction hw with
    | refl => exact Or.inl ⟨hu, .refl⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨hb, hub⟩ | ⟨hb, s, hs, hsb, hus⟩
      · rcases hbc with h | h
        · by_cases hc : K c
          · exact Or.inl ⟨hc, hub.tail (Or.inl ⟨hb, hc, .single h⟩)⟩
          · exact Or.inr ⟨hc, b, hb, .single h, hub⟩
        · exact Or.inl ⟨(h₂ _ _ h).2, hub.tail (Or.inr h)⟩
      · rcases hbc with h | h
        · by_cases hc : K c
          · exact Or.inl ⟨hc, hus.tail (Or.inl ⟨hs, hc, hsb.tail h⟩)⟩
          · exact Or.inr ⟨hc, s, hs, hsb.tail h, hus⟩
        · exact absurd (h₂ _ _ h).1 hb
  rcases key v huv with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd hv h

/-! ### Three and four rows -/

variable (n : ℕ)

/-- The links of `L₁` placed above `L₂`: links of `L₁` among the points `0, …, 2n - 1`, and links
of `L₂`, shifted by `n`, among the points `n, …, 3n - 1`. -/
def link3 (L₁ L₂ : ℕ → ℕ → Prop) (p q : ℕ) : Prop :=
  (p < 2 * n ∧ q < 2 * n ∧ Sym L₁ p q) ∨
    (n ≤ p ∧ n ≤ q ∧ p < 3 * n ∧ q < 3 * n ∧ Sym L₂ (p - n) (q - n))

/-- Connectedness in the picture of `L₁` placed above `L₂`. -/
def conn3 (L₁ L₂ : ℕ → ℕ → Prop) : ℕ → ℕ → Prop := ReflTransGen (link3 n L₁ L₂)

/-- The position in the three rows of an outer point `x` of the stacked diagram: the top point `x`
of the upper diagram, or the bottom point `x - n` of the lower diagram. -/
def outer (x : ℕ) : ℕ := if x < n then x else x + n

/-- The stacked diagram of `L₁` placed above `L₂`: two of its points are linked when their positions
in the three rows are connected. -/
def comp (L₁ L₂ : ℕ → ℕ → Prop) (x y : ℕ) : Prop := conn3 n L₁ L₂ (outer n x) (outer n y)

/-- The links of `L₁`, `L₂`, `L₃` placed above each other in four rows. -/
def link4 (L₁ L₂ L₃ : ℕ → ℕ → Prop) (p q : ℕ) : Prop :=
  link3 n L₁ L₂ p q ∨
    (2 * n ≤ p ∧ 2 * n ≤ q ∧ p < 4 * n ∧ q < 4 * n ∧ Sym L₃ (p - 2 * n) (q - 2 * n))

/-- Connectedness in the four-row picture. -/
def conn4 (L₁ L₂ L₃ : ℕ → ℕ → Prop) : ℕ → ℕ → Prop := ReflTransGen (link4 n L₁ L₂ L₃)

variable {n}

theorem link3_symm {L₁ L₂ : ℕ → ℕ → Prop} {p q : ℕ} (h : link3 n L₁ L₂ p q) :
    link3 n L₁ L₂ q p := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨h2, h1, h3.symm⟩
  · exact Or.inr ⟨h2, h1, h4, h3, h5.symm⟩

theorem link4_symm {L₁ L₂ L₃ : ℕ → ℕ → Prop} {p q : ℕ} (h : link4 n L₁ L₂ L₃ p q) :
    link4 n L₁ L₂ L₃ q p := by
  rcases h with h | ⟨h1, h2, h3, h4, h5⟩
  · exact Or.inl (link3_symm h)
  · exact Or.inr ⟨h2, h1, h4, h3, h5.symm⟩

theorem conn3_symm {L₁ L₂ : ℕ → ℕ → Prop} {p q : ℕ} (h : conn3 n L₁ L₂ p q) :
    conn3 n L₁ L₂ q p :=
  rtg_symm (fun _ _ => link3_symm) h

theorem conn4_symm {L₁ L₂ L₃ : ℕ → ℕ → Prop} {p q : ℕ} (h : conn4 n L₁ L₂ L₃ p q) :
    conn4 n L₁ L₂ L₃ q p :=
  rtg_symm (fun _ _ => link4_symm) h

theorem link3_lt {L₁ L₂ : ℕ → ℕ → Prop} {p q : ℕ} (h : link3 n L₁ L₂ p q) :
    p < 3 * n ∧ q < 3 * n := by
  rcases h with ⟨h1, h2, -⟩ | ⟨-, -, h3, h4, -⟩ <;> omega

theorem link4_lt {L₁ L₂ L₃ : ℕ → ℕ → Prop} {p q : ℕ} (h : link4 n L₁ L₂ L₃ p q) :
    p < 4 * n ∧ q < 4 * n := by
  rcases h with h | ⟨-, -, h3, h4, -⟩
  · have := link3_lt h; omega
  · omega

theorem conn3_lt {L₁ L₂ : ℕ → ℕ → Prop} {p q : ℕ} (h : conn3 n L₁ L₂ p q) :
    p = q ∨ (p < 3 * n ∧ q < 3 * n) :=
  rtg_bound (fun _ _ => link3_lt) h

theorem conn4_lt {L₁ L₂ L₃ : ℕ → ℕ → Prop} {p q : ℕ} (h : conn4 n L₁ L₂ L₃ p q) :
    p = q ∨ (p < 4 * n ∧ q < 4 * n) :=
  rtg_bound (fun _ _ => link4_lt) h

theorem conn3_le_conn4 {L₁ L₂ L₃ : ℕ → ℕ → Prop} {p q : ℕ} (h : conn3 n L₁ L₂ p q) :
    conn4 n L₁ L₂ L₃ p q :=
  ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ h

theorem outer_lt {x : ℕ} (hx : x < 2 * n) : outer n x < 3 * n := by
  unfold outer; split_ifs <;> omega

/-! ### Deleting the second row: `(L₁ ∘ L₂) ∘ L₃` -/

/-- The position in the four rows of a point of the picture of `L₁ ∘ L₂` placed above `L₃`. -/
def e₁ (p : ℕ) : ℕ := if p < n then p else p + n

/-- The inverse of `e₁` on its image. -/
def g₁ (p : ℕ) : ℕ := if p < n then p else p - n

/-- The links of `L₃` in the four-row picture. -/
def linkC (L₃ : ℕ → ℕ → Prop) (p q : ℕ) : Prop :=
  2 * n ≤ p ∧ 2 * n ≤ q ∧ p < 4 * n ∧ q < 4 * n ∧ Sym L₃ (p - 2 * n) (q - 2 * n)

/-- Two points of the picture of `L₁ ∘ L₂` placed above `L₃` are connected exactly when their
positions in the four-row picture are connected. -/
theorem conn3_comp_left {L₁ L₂ L₃ : ℕ → ℕ → Prop} {p q : ℕ} (hp : p < 3 * n) (hq : q < 3 * n) :
    conn3 n (comp n L₁ L₂) L₃ p q ↔ conn4 n L₁ L₂ L₃ (e₁ (n := n) p) (e₁ (n := n) q) := by
  constructor
  · intro h
    refine ReflTransGen.lift' (e₁ (n := n)) (fun a b hab => ?_) _ _ h
    rcases hab with ⟨ha, hb, hab | hab⟩ | ⟨ha, hb, ha', hb', hab⟩
    · show conn4 n L₁ L₂ L₃ (e₁ (n := n) a) (e₁ (n := n) b)
      have he : ∀ x, x < 2 * n → e₁ (n := n) x = outer n x := fun x _ => rfl
      rw [he a ha, he b hb]
      exact conn3_le_conn4 hab
    · show conn4 n L₁ L₂ L₃ (e₁ (n := n) a) (e₁ (n := n) b)
      have he : ∀ x, x < 2 * n → e₁ (n := n) x = outer n x := fun x _ => rfl
      rw [he a ha, he b hb]
      exact conn4_symm (conn3_le_conn4 hab)
    · show conn4 n L₁ L₂ L₃ (e₁ (n := n) a) (e₁ (n := n) b)
      have ea : e₁ (n := n) a = a + n := by unfold e₁; split_ifs <;> omega
      have eb : e₁ (n := n) b = b + n := by unfold e₁; split_ifs <;> omega
      rw [ea, eb]
      have e3 : a + n - 2 * n = a - n := by omega
      have e4 : b + n - 2 * n = b - n := by omega
      exact .single (Or.inr ⟨by omega, by omega, by omega, by omega, by rw [e3, e4]; exact hab⟩)
  · intro h
    have hK : ∀ x, x < 3 * n → (e₁ (n := n) x < n ∨ 2 * n ≤ e₁ (n := n) x) := by
      intro x _; simp only [e₁]; split_ifs <;> omega
    have h' := retract (R₁ := link3 n L₁ L₂) (R₂ := linkC (n := n) L₃)
      (fun w => w < n ∨ 2 * n ≤ w) (fun a b h => by unfold linkC at h; omega) (hK p hp) h
      (hK q hq)
    have hg : ∀ x, x < 3 * n → g₁ (n := n) (e₁ (n := n) x) = x := by
      intro x _; simp only [e₁, g₁]; split_ifs <;> omega
    rw [← hg p hp, ← hg q hq]
    refine ReflTransGen.lift' (g₁ (n := n)) (fun a b hab => ?_) _ _ h'
    rcases hab with ⟨ha, hb, hab⟩ | ⟨ha, hb, ha', hb', hab⟩
    · show conn3 n (comp n L₁ L₂) L₃ (g₁ (n := n) a) (g₁ (n := n) b)
      rcases conn3_lt hab with rfl | ⟨ha', hb'⟩
      · exact .refl
      · refine .single (Or.inl ⟨?_, ?_, Or.inl ?_⟩)
        · simp only [g₁]; split_ifs <;> omega
        · simp only [g₁]; split_ifs <;> omega
        · have ho : ∀ x, x < 3 * n → (x < n ∨ 2 * n ≤ x) → outer n (g₁ (n := n) x) = x := by
            intro x _ _; simp only [outer, g₁]; split_ifs <;> omega
          unfold comp; rw [ho a ha' ha, ho b hb' hb]; exact hab
    · show conn3 n (comp n L₁ L₂) L₃ (g₁ (n := n) a) (g₁ (n := n) b)
      have ga : g₁ (n := n) a = a - n := by unfold g₁; split_ifs <;> omega
      have gb : g₁ (n := n) b = b - n := by unfold g₁; split_ifs <;> omega
      rw [ga, gb]
      have e3 : a - n - n = a - 2 * n := by omega
      have e4 : b - n - n = b - 2 * n := by omega
      exact .single (Or.inr ⟨by omega, by omega, by omega, by omega, by rw [e3, e4]; exact hab⟩)

/-! ### Deleting the third row: `L₁ ∘ (L₂ ∘ L₃)` -/

/-- The position in the four rows of a point of the picture of `L₁` placed above `L₂ ∘ L₃`. -/
def e₂ (p : ℕ) : ℕ := if p < 2 * n then p else p + n

/-- The inverse of `e₂` on its image. -/
def g₂ (p : ℕ) : ℕ := if p < 2 * n then p else p - n

/-- The links of `L₁` in the four-row picture. -/
def linkA (L₁ : ℕ → ℕ → Prop) (p q : ℕ) : Prop := p < 2 * n ∧ q < 2 * n ∧ Sym L₁ p q

/-- The links of `L₂` and `L₃` in the four-row picture. -/
def linkBC (L₂ L₃ : ℕ → ℕ → Prop) (p q : ℕ) : Prop :=
  (n ≤ p ∧ n ≤ q ∧ p < 3 * n ∧ q < 3 * n ∧ Sym L₂ (p - n) (q - n)) ∨
    (2 * n ≤ p ∧ 2 * n ≤ q ∧ p < 4 * n ∧ q < 4 * n ∧ Sym L₃ (p - 2 * n) (q - 2 * n))

theorem link4_iff {L₁ L₂ L₃ : ℕ → ℕ → Prop} {p q : ℕ} :
    link4 n L₁ L₂ L₃ p q ↔ linkBC (n := n) L₂ L₃ p q ∨ linkA (n := n) L₁ p q := by
  unfold link4 link3 linkBC linkA; tauto

theorem linkBC_ge {L₂ L₃ : ℕ → ℕ → Prop} {p q : ℕ} (h : linkBC (n := n) L₂ L₃ p q) :
    n ≤ p ∧ n ≤ q := by
  unfold linkBC at h; omega

theorem linkBC_lt {L₂ L₃ : ℕ → ℕ → Prop} {p q : ℕ} (h : linkBC (n := n) L₂ L₃ p q) :
    p < 4 * n ∧ q < 4 * n := by
  unfold linkBC at h; omega

/-- The picture of `L₂` placed above `L₃`, shifted by `n`, is the picture of the links of `L₂` and
`L₃` in the four rows. -/
theorem link3_shift {L₂ L₃ : ℕ → ℕ → Prop} {p q : ℕ} :
    link3 n L₂ L₃ p q ↔ linkBC (n := n) L₂ L₃ (p + n) (q + n) := by
  unfold link3 linkBC
  have e1 : p + n - n = p := by omega
  have e2 : q + n - n = q := by omega
  have e3 : p + n - 2 * n = p - n := by omega
  have e4 : q + n - 2 * n = q - n := by omega
  rw [e1, e2, e3, e4]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · exact Or.inl ⟨by omega, by omega, by omega, by omega, h3⟩
    · exact Or.inr ⟨by omega, by omega, by omega, by omega, h5⟩
  · rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · exact Or.inl ⟨by omega, by omega, h5⟩
    · exact Or.inr ⟨by omega, by omega, by omega, by omega, h5⟩

theorem conn3_shift {L₂ L₃ : ℕ → ℕ → Prop} {p q : ℕ} :
    conn3 n L₂ L₃ p q ↔ ReflTransGen (linkBC (n := n) L₂ L₃) (p + n) (q + n) := by
  constructor
  · intro h
    exact ReflTransGen.lift (· + n) (fun a b hab => link3_shift.1 hab) _ _ h
  · intro h
    have key : ∀ a b, ReflTransGen (linkBC (n := n) L₂ L₃) a b → n ≤ a →
        conn3 n L₂ L₃ (a - n) (b - n) := by
      intro a b hab ha
      refine ReflTransGen.lift' (· - n) (fun x y hxy => .single ?_) _ _ hab
      have := linkBC_ge hxy
      show link3 n L₂ L₃ (x - n) (y - n)
      apply link3_shift.2
      rw [Nat.sub_add_cancel this.1, Nat.sub_add_cancel this.2]
      exact hxy
    simpa using key _ _ h (by omega)

/-- Two points of the picture of `L₁` placed above `L₂ ∘ L₃` are connected exactly when their
positions in the four-row picture are connected. -/
theorem conn3_comp_right {L₁ L₂ L₃ : ℕ → ℕ → Prop} {p q : ℕ} (hp : p < 3 * n) (hq : q < 3 * n) :
    conn3 n L₁ (comp n L₂ L₃) p q ↔ conn4 n L₁ L₂ L₃ (e₂ (n := n) p) (e₂ (n := n) q) := by
  have hc : conn4 n L₁ L₂ L₃ = ReflTransGen (fun a b => linkBC (n := n) L₂ L₃ a b ∨
      linkA (n := n) L₁ a b) := by
    unfold conn4; congr 1; funext a b; exact propext link4_iff
  have ho : ∀ x, n ≤ x → x < 3 * n → outer n (x - n) + n = e₂ (n := n) x := by
    intro x _ _; simp only [outer, e₂]; split_ifs <;> omega
  constructor
  · intro h
    refine ReflTransGen.lift' (e₂ (n := n)) (fun a b hab => ?_) _ _ h
    rcases hab with ⟨ha, hb, hab⟩ | ⟨ha, hb, ha', hb', hab⟩
    · show conn4 n L₁ L₂ L₃ (e₂ (n := n) a) (e₂ (n := n) b)
      have he : ∀ x, x < 2 * n → e₂ (n := n) x = x := fun x hx => by unfold e₂; simp [hx]
      rw [he a ha, he b hb]
      exact .single (Or.inl (Or.inl ⟨ha, hb, hab⟩))
    · show conn4 n L₁ L₂ L₃ (e₂ (n := n) a) (e₂ (n := n) b)
      rw [hc, ← ho a ha ha', ← ho b hb hb']
      have hBC : ∀ x y, ReflTransGen (linkBC (n := n) L₂ L₃) x y →
          ReflTransGen (fun a b => linkBC (n := n) L₂ L₃ a b ∨ linkA (n := n) L₁ a b) x y :=
        fun x y h => ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ h
      rcases hab with hab | hab
      · exact hBC _ _ (conn3_shift.1 hab)
      · exact rtg_symm (fun _ _ h => h.elim (fun h => Or.inl (by
            unfold linkBC at h ⊢; rcases h with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
            · exact Or.inl ⟨h2, h1, h4, h3, h5.symm⟩
            · exact Or.inr ⟨h2, h1, h4, h3, h5.symm⟩))
          (fun h => Or.inr (by
            unfold linkA at h ⊢; exact ⟨h.2.1, h.1, h.2.2.symm⟩))) (hBC _ _ (conn3_shift.1 hab))
  · intro h
    rw [hc] at h
    have hK : ∀ x, x < 3 * n → (e₂ (n := n) x < 2 * n ∨ 3 * n ≤ e₂ (n := n) x) := by
      intro x _; simp only [e₂]; split_ifs <;> omega
    have h' := retract (R₁ := linkBC (n := n) L₂ L₃) (R₂ := linkA (n := n) L₁)
      (fun w => w < 2 * n ∨ 3 * n ≤ w) (fun a b h => by unfold linkA at h; omega) (hK p hp) h
      (hK q hq)
    have hg : ∀ x, x < 3 * n → g₂ (n := n) (e₂ (n := n) x) = x := by
      intro x _; simp only [e₂, g₂]; split_ifs <;> omega
    rw [← hg p hp, ← hg q hq]
    refine ReflTransGen.lift' (g₂ (n := n)) (fun a b hab => ?_) _ _ h'
    rcases hab with ⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩
    · show conn3 n L₁ (comp n L₂ L₃) (g₂ (n := n) a) (g₂ (n := n) b)
      rcases rtg_bound_ge (fun _ _ => linkBC_ge) hab with rfl | ⟨ha', hb'⟩
      · exact .refl
      · have hlt := rtg_bound (fun _ _ => linkBC_lt) hab
        rcases hlt with rfl | ⟨ha'', hb''⟩
        · exact .refl
        refine .single (Or.inr ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩)
        · simp only [g₂]; split_ifs <;> omega
        · simp only [g₂]; split_ifs <;> omega
        · simp only [g₂]; split_ifs <;> omega
        · simp only [g₂]; split_ifs <;> omega
        · have hgo : ∀ x, n ≤ x → x < 4 * n → (x < 2 * n ∨ 3 * n ≤ x) →
              outer n (g₂ (n := n) x - n) + n = x := by
            intro x _ _ _; simp only [outer, g₂]; split_ifs <;> omega
          unfold comp
          apply conn3_shift.2
          rw [hgo a ha' ha'' ha, hgo b hb' hb'' hb]
          exact hab
    · show conn3 n L₁ (comp n L₂ L₃) (g₂ (n := n) a) (g₂ (n := n) b)
      have : a < 2 * n ∧ b < 2 * n := ⟨ha, hb⟩
      have ga : g₂ (n := n) a = a := by unfold g₂; simp [this.1]
      have gb : g₂ (n := n) b = b := by unfold g₂; simp [this.2]
      rw [ga, gb]
      exact .single (Or.inl ⟨ha, hb, hab⟩)

/-- Stacking diagrams is associative: for points `x, y < 2n`,
`(L₁ ∘ L₂) ∘ L₃` links `x` and `y` exactly when `L₁ ∘ (L₂ ∘ L₃)` does. -/
theorem comp_assoc (L₁ L₂ L₃ : ℕ → ℕ → Prop) {x y : ℕ} (hx : x < 2 * n) (hy : y < 2 * n) :
    comp n (comp n L₁ L₂) L₃ x y ↔ comp n L₁ (comp n L₂ L₃) x y := by
  show conn3 n (comp n L₁ L₂) L₃ (outer n x) (outer n y) ↔
    conn3 n L₁ (comp n L₂ L₃) (outer n x) (outer n y)
  rw [conn3_comp_left (outer_lt hx) (outer_lt hy), conn3_comp_right (outer_lt hx) (outer_lt hy)]
  have h : ∀ z, z < 2 * n → e₁ (n := n) (outer n z) = e₂ (n := n) (outer n z) := by
    intro z _; simp only [e₁, e₂, outer]; split_ifs <;> omega
  rw [h x hx, h y hy]

/-! ### Counting components -/

open Classical in
/-- The points `p ∈ S` that are least among the points of `S` related to them by `c`. -/
noncomputable def minSet (c : ℕ → ℕ → Prop) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun p => ∀ q ∈ S, c p q → p ≤ q

theorem mem_minSet {c : ℕ → ℕ → Prop} {S : Finset ℕ} {p : ℕ} :
    p ∈ minSet c S ↔ p ∈ S ∧ ∀ q ∈ S, c p q → p ≤ q := by
  classical
  unfold minSet; exact Finset.mem_filter

/-- The number of points `p ∈ S` that are least among the points of `S` related to them by `c`,
which counts the components meeting `S` when `c` is an equivalence relation. -/
noncomputable def numMin (c : ℕ → ℕ → Prop) (S : Finset ℕ) : ℕ :=
  (minSet c S).card

open Classical in
/-- A strictly monotone map that carries `c` on `S` to `c'` on the image preserves the count. -/
theorem numMin_image {c c' : ℕ → ℕ → Prop} {S : Finset ℕ} {f : ℕ → ℕ} (hf : StrictMono f)
    (hc : ∀ p ∈ S, ∀ q ∈ S, c p q ↔ c' (f p) (f q)) : numMin c S = numMin c' (S.image f) := by
  unfold numMin minSet
  rw [Finset.filter_image, Finset.card_image_of_injective _ hf.injective]
  congr 1
  refine Finset.filter_congr fun p hp => ?_
  simp only [Finset.forall_mem_image]
  refine forall₂_congr fun q hq => ?_
  rw [hc p hp q hq, hf.le_iff_le]

/-- The count depends only on the relation on `S`. -/
theorem numMin_congr {c c' : ℕ → ℕ → Prop} {S : Finset ℕ} (hc : ∀ p ∈ S, ∀ q ∈ S, c p q ↔ c' p q) :
    numMin c S = numMin c' S := by
  rw [numMin_image (f := id) strictMono_id hc, Finset.image_id]

open Classical in
/-- If `T ⊆ S` is closed under a symmetric relation `c` within `S`, the count over `S` is the sum
of the counts over `T` and over `S \ T`. -/
theorem numMin_split {c : ℕ → ℕ → Prop} (hsymm : ∀ p q, c p q → c q p) {S T : Finset ℕ}
    (hTS : T ⊆ S) (hT : ∀ p ∈ T, ∀ q ∈ S, c p q → q ∈ T) :
    numMin c S = numMin c T + numMin c (S \ T) := by
  unfold numMin minSet
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    by_cases hp : p ∈ T
    · constructor
      · rintro ⟨-, h⟩; exact Or.inl ⟨hp, fun q hq hc => h q (hTS hq) hc⟩
      · rintro (⟨-, h⟩ | ⟨⟨-, h'⟩, -⟩)
        · exact ⟨hTS hp, fun q hq hc => h q (hT p hp q hq hc) hc⟩
        · exact absurd hp h'
    · constructor
      · rintro ⟨hpS, h⟩; exact Or.inr ⟨⟨hpS, hp⟩, fun q hq hc => h q hq.1 hc⟩
      · rintro (⟨h', -⟩ | ⟨⟨hpS, -⟩, h⟩)
        · exact absurd h' hp
        · refine ⟨hpS, fun q hq hc => h q ⟨hq, fun hqT => hp ?_⟩ hc⟩
          exact hT q hqT p hpS (hsymm _ _ hc)
  · rw [Finset.disjoint_left]
    intro p hp hp'
    exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hp').1).2 (Finset.mem_filter.1 hp).1

open Classical in
/-- If every point of `S` is related by the equivalence relation `c` to a point of `T` and every
point of `T` to a point of `S`, then `S` and `T` meet the same components, and the counts agree. -/
theorem numMin_eq_of_cover {c : ℕ → ℕ → Prop} (hsymm : ∀ p q, c p q → c q p)
    (htrans : ∀ p q r, c p q → c q r → c p r) {S T : Finset ℕ}
    (hST : ∀ p ∈ S, ∃ q ∈ T, c p q) (hTS : ∀ q ∈ T, ∃ p ∈ S, c q p) :
    numMin c S = numMin c T := by
  unfold numMin minSet
  have neT : ∀ p ∈ S, (T.filter (c p)).Nonempty := fun p hp => by
    obtain ⟨q, hq, hc⟩ := hST p hp
    exact ⟨q, Finset.mem_filter.2 ⟨hq, hc⟩⟩
  have neS : ∀ q ∈ T, (S.filter (c q)).Nonempty := fun q hq => by
    obtain ⟨p, hp, hc⟩ := hTS q hq
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hc⟩⟩
  -- the least element of a filter set, and its properties
  have least : ∀ (U : Finset ℕ) (P : ℕ → Prop) (h : (U.filter P).Nonempty),
      (U.filter P).min' h ∈ U ∧ P ((U.filter P).min' h) ∧
        ∀ r ∈ U, P r → (U.filter P).min' h ≤ r := by
    intro U P h
    have hm := Finset.min'_mem _ h
    rw [Finset.mem_filter] at hm
    exact ⟨hm.1, hm.2, fun r hr hP => Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hr, hP⟩)⟩
  refine Finset.card_bij' (fun p hp => (T.filter (c p)).min' (neT p (Finset.mem_filter.1 hp).1))
    (fun q hq => (S.filter (c q)).min' (neS q (Finset.mem_filter.1 hq).1)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpS, -⟩ := Finset.mem_filter.1 hp
    obtain ⟨h1, h2, h3⟩ := least T (c p) (neT p hpS)
    exact Finset.mem_filter.2 ⟨h1, fun r hr hc => h3 r hr (htrans _ _ _ h2 hc)⟩
  · intro q hq
    obtain ⟨hqT, -⟩ := Finset.mem_filter.1 hq
    obtain ⟨h1, h2, h3⟩ := least S (c q) (neS q hqT)
    exact Finset.mem_filter.2 ⟨h1, fun r hr hc => h3 r hr (htrans _ _ _ h2 hc)⟩
  · intro p hp
    obtain ⟨hpS, hmin⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, h2, -⟩ := least T (c p) (neT p hpS)
    obtain ⟨k1, k2, k3⟩ := least S (c ((T.filter (c p)).min' (neT p hpS)))
      (neS _ (least T (c p) (neT p hpS)).1)
    refine le_antisymm (k3 p hpS (hsymm _ _ h2)) (hmin _ k1 (htrans _ _ _ h2 k2))
  · intro q hq
    obtain ⟨hqT, hmin⟩ := Finset.mem_filter.1 hq
    obtain ⟨-, h2, -⟩ := least S (c q) (neS q hqT)
    obtain ⟨k1, k2, k3⟩ := least T (c ((S.filter (c q)).min' (neS q hqT)))
      (neT _ (least S (c q) (neS q hqT)).1)
    refine le_antisymm (k3 q hqT (hsymm _ _ h2)) (hmin _ k1 (htrans _ _ _ h2 k2))

open Classical in
/-- The points `p ∈ [a, b)` whose component under `c` lies in `[lo, hi)`. -/
noncomputable def window (c : ℕ → ℕ → Prop) (a b lo hi : ℕ) : Finset ℕ :=
  (Finset.Ico a b).filter fun p => ∀ q, c p q → lo ≤ q ∧ q < hi

open Classical in
theorem mem_window {c : ℕ → ℕ → Prop} {a b lo hi p : ℕ} :
    p ∈ window c a b lo hi ↔ (a ≤ p ∧ p < b) ∧ ∀ q, c p q → lo ≤ q ∧ q < hi := by
  unfold window; rw [Finset.mem_filter, Finset.mem_Ico]

variable (n) in
/-- The number `κ(L₁, L₂)` of connected components of the picture of `L₁` placed above `L₂` that lie
in the middle row, counted by their least points. -/
noncomputable def kappa (L₁ L₂ : ℕ → ℕ → Prop) : ℕ :=
  numMin (conn3 n L₁ L₂) (window (conn3 n L₁ L₂) n (2 * n) n (2 * n))

theorem conn4_trans {L₁ L₂ L₃ : ℕ → ℕ → Prop} {p q r : ℕ} (h : conn4 n L₁ L₂ L₃ p q)
    (h' : conn4 n L₁ L₂ L₃ q r) : conn4 n L₁ L₂ L₃ p r := ReflTransGen.trans h h'

/-- A component of the picture of `L₁` placed above `L₂` inside the middle row is a component of the
four-row picture. -/
theorem conn4_iff_of_mid {L₁ L₂ L₃ : ℕ → ℕ → Prop} {p : ℕ}
    (hp : ∀ q, conn3 n L₁ L₂ p q → n ≤ q ∧ q < 2 * n) (q : ℕ) :
    conn4 n L₁ L₂ L₃ p q ↔ conn3 n L₁ L₂ p q := by
  refine ⟨fun h => ?_, conn3_le_conn4⟩
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    rcases hbc with h | ⟨h1, -⟩
    · exact ih.tail h
    · have := hp b ih; omega

theorem kappa_eq_left (L₁ L₂ L₃ : ℕ → ℕ → Prop) :
    kappa n L₁ L₂ = numMin (conn4 n L₁ L₂ L₃) (window (conn4 n L₁ L₂ L₃) n (2 * n) n (2 * n)) := by
  have hw : window (conn3 n L₁ L₂) n (2 * n) n (2 * n) =
      window (conn4 n L₁ L₂ L₃) n (2 * n) n (2 * n) := by
    ext p
    rw [mem_window, mem_window]
    refine and_congr_right fun _ => ⟨fun h q hq => h q ((conn4_iff_of_mid h q).1 hq),
      fun h q hq => h q (conn3_le_conn4 hq)⟩
  unfold kappa
  rw [hw]
  refine numMin_congr fun p hp q _ => ?_
  rw [hw] at *
  exact ((conn4_iff_of_mid (fun q hq => (mem_window.1 hp).2 q (conn3_le_conn4 hq)) q)).symm

/-- A component of the picture of `L₂` placed above `L₃` inside the middle row is, shifted by `n`, a
component of the four-row picture. -/
theorem conn4_iff_of_mid_shift {L₁ L₂ L₃ : ℕ → ℕ → Prop} {p : ℕ}
    (hp : ∀ q, conn3 n L₂ L₃ p q → n ≤ q ∧ q < 2 * n) (q : ℕ) :
    conn4 n L₁ L₂ L₃ (p + n) q ↔ n ≤ q ∧ conn3 n L₂ L₃ p (q - n) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨by omega, by rw [Nat.add_sub_cancel]; exact .refl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hb, ih⟩ := ih
      rcases link4_iff.1 hbc with h | h
      · have hc := (linkBC_ge h).2
        refine ⟨hc, ih.tail (link3_shift.2 ?_)⟩
        rw [Nat.sub_add_cancel hb, Nat.sub_add_cancel hc]; exact h
      · have := hp _ ih; unfold linkA at h; omega
  · rintro ⟨hq, h⟩
    have := conn3_shift.1 h
    rw [Nat.sub_add_cancel hq] at this
    exact ReflTransGen.mono (fun _ _ h => link4_iff.2 (Or.inl h)) _ _ this

theorem kappa_eq_right (L₁ L₂ L₃ : ℕ → ℕ → Prop) :
    kappa n L₂ L₃ = numMin (conn4 n L₁ L₂ L₃) (window (conn4 n L₁ L₂ L₃) (2 * n) (3 * n) (2 * n)
      (3 * n)) := by
  unfold kappa
  have himg : (window (conn3 n L₂ L₃) n (2 * n) n (2 * n)).image (· + n) =
      window (conn4 n L₁ L₂ L₃) (2 * n) (3 * n) (2 * n) (3 * n) := by
    ext r
    rw [Finset.mem_image, mem_window]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_window] at hp
      refine ⟨by omega, fun q hq => ?_⟩
      obtain ⟨hq1, hq2⟩ := (conn4_iff_of_mid_shift hp.2 q).1 hq
      have := hp.2 _ hq2; omega
    · rintro ⟨hr, h⟩
      refine ⟨r - n, mem_window.2 ⟨by omega, fun q hq => ?_⟩, by omega⟩
      have := conn3_shift.1 hq
      rw [Nat.sub_add_cancel (by omega : n ≤ r)] at this
      have := h _ (ReflTransGen.mono (fun _ _ h => link4_iff.2 (Or.inl h)) _ _ this)
      omega
  rw [← himg]
  refine numMin_image (strictMono_id.add_const n) fun p hp q _ => ?_
  rw [conn4_iff_of_mid_shift (mem_window.1 hp).2]
  simp

theorem kappa_eq_comp_left (L₁ L₂ L₃ : ℕ → ℕ → Prop) :
    kappa n (comp n L₁ L₂) L₃ = numMin (conn4 n L₁ L₂ L₃)
      (window (conn4 n L₁ L₂ L₃) (2 * n) (3 * n) n (3 * n)) := by
  unfold kappa
  have he : ∀ p, n ≤ p → e₁ (n := n) p = p + n := fun p hp => by unfold e₁; split_ifs <;> omega
  have himg : (window (conn3 n (comp n L₁ L₂) L₃) n (2 * n) n (2 * n)).image (· + n) =
      window (conn4 n L₁ L₂ L₃) (2 * n) (3 * n) n (3 * n) := by
    ext r
    rw [Finset.mem_image, mem_window]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_window] at hp
      refine ⟨by omega, fun q hq => ?_⟩
      rcases conn4_lt hq with rfl | ⟨-, hq4⟩
      · omega
      by_cases hqm : n ≤ q ∧ q < 2 * n
      · omega
      have hg : e₁ (n := n) (g₁ (n := n) q) = q := by
        unfold e₁ g₁; split_ifs <;> omega
      have hg3 : g₁ (n := n) q < 3 * n := by unfold g₁; split_ifs <;> omega
      rw [← he p hp.1.1, ← hg, ← conn3_comp_left (by omega) hg3] at hq
      have := hp.2 _ hq
      unfold g₁ at this; split_ifs at this <;> omega
    · rintro ⟨hr, h⟩
      refine ⟨r - n, mem_window.2 ⟨by omega, fun q hq => ?_⟩, by omega⟩
      rcases conn3_lt hq with rfl | ⟨-, hq3⟩
      · omega
      have := (conn3_comp_left (by omega) hq3).1 hq
      rw [he _ (by omega), Nat.sub_add_cancel (by omega : n ≤ r)] at this
      have := h _ this
      unfold e₁ at this; split_ifs at this <;> omega
  rw [← himg]
  refine numMin_image (strictMono_id.add_const n) fun p hp q hq => ?_
  have hp' := (mem_window.1 hp).1
  have hq' := (mem_window.1 hq).1
  rw [conn3_comp_left (by omega) (by omega), he p hp'.1, he q hq'.1]

theorem kappa_eq_comp_right (L₁ L₂ L₃ : ℕ → ℕ → Prop) :
    kappa n L₁ (comp n L₂ L₃) = numMin (conn4 n L₁ L₂ L₃)
      (window (conn4 n L₁ L₂ L₃) n (2 * n) n (3 * n)) := by
  unfold kappa
  have he : ∀ p, p < 2 * n → e₂ (n := n) p = p := fun p hp => by unfold e₂; simp [hp]
  have hw : window (conn3 n L₁ (comp n L₂ L₃)) n (2 * n) n (2 * n) =
      window (conn4 n L₁ L₂ L₃) n (2 * n) n (3 * n) := by
    ext r
    rw [mem_window, mem_window]
    refine and_congr_right fun hr => ⟨fun h q hq => ?_, fun h q hq => ?_⟩
    · rcases conn4_lt hq with rfl | ⟨-, hq4⟩
      · omega
      by_cases hqm : 2 * n ≤ q ∧ q < 3 * n
      · omega
      have hg : e₂ (n := n) (g₂ (n := n) q) = q := by
        unfold e₂ g₂; split_ifs <;> omega
      have hg3 : g₂ (n := n) q < 3 * n := by unfold g₂; split_ifs <;> omega
      rw [← he r hr.2, ← hg, ← conn3_comp_right (by omega) hg3] at hq
      have := h _ hq
      unfold g₂ at this; split_ifs at this <;> omega
    · rcases conn3_lt hq with rfl | ⟨-, hq3⟩
      · omega
      have := (conn3_comp_right (by omega) hq3).1 hq
      rw [he _ hr.2] at this
      have := h _ this
      unfold e₂ at this; split_ifs at this <;> omega
  rw [hw]
  refine numMin_congr fun p hp q hq => ?_
  have hp' := (mem_window.1 hp).1
  have hq' := (mem_window.1 hq).1
  rw [conn3_comp_right (by omega) (by omega), he p hp'.2, he q hq'.2]

/-- The cocycle law of the number of components formed in the middle row:
`κ(L₁, L₂) + κ(L₁ ∘ L₂, L₃) = κ(L₂, L₃) + κ(L₁, L₂ ∘ L₃)`. -/
theorem kappa_cocycle (L₁ L₂ L₃ : ℕ → ℕ → Prop) :
    kappa n L₁ L₂ + kappa n (comp n L₁ L₂) L₃ = kappa n L₂ L₃ + kappa n L₁ (comp n L₂ L₃) := by
  rw [kappa_eq_left L₁ L₂ L₃, kappa_eq_comp_left, kappa_eq_right L₁, kappa_eq_comp_right]
  set c := conn4 n L₁ L₂ L₃
  have hsymm : ∀ p q, c p q → c q p := fun _ _ => conn4_symm
  have htrans : ∀ p q r, c p q → c q r → c p r := fun _ _ _ => conn4_trans
  set S₁ := window c n (2 * n) n (2 * n)
  set S₂ := window c (2 * n) (3 * n) n (3 * n)
  set S₃ := window c (2 * n) (3 * n) (2 * n) (3 * n)
  set S₄ := window c n (2 * n) n (3 * n)
  have h14 : S₁ ⊆ S₄ := fun p hp => by
    rw [mem_window] at hp ⊢; exact ⟨hp.1, fun q hq => by have := hp.2 q hq; omega⟩
  have h32 : S₃ ⊆ S₂ := fun p hp => by
    rw [mem_window] at hp ⊢; exact ⟨⟨by omega, hp.1.2⟩, fun q hq => by have := hp.2 q hq; omega⟩
  have e4 := numMin_split hsymm h14 (fun p hp q hq hc => by
    rw [mem_window] at hp hq ⊢
    exact ⟨hq.1, fun r hr => hp.2 r (htrans _ _ _ hc hr)⟩)
  have e2 := numMin_split hsymm h32 (fun p hp q hq hc => by
    rw [mem_window] at hp hq ⊢
    exact ⟨hq.1, fun r hr => hp.2 r (htrans _ _ _ hc hr)⟩)
  have e24 : numMin c (S₂ \ S₃) = numMin c (S₄ \ S₁) := by
    refine numMin_eq_of_cover hsymm htrans (fun p hp => ?_) (fun q hq => ?_)
    · obtain ⟨hp2, hp3⟩ := Finset.mem_sdiff.1 hp
      rw [mem_window] at hp2 hp3
      obtain ⟨r, hr, hr'⟩ : ∃ r, c p r ∧ ¬(2 * n ≤ r ∧ r < 3 * n) := by
        by_contra hcon
        exact hp3 ⟨hp2.1, fun r hr => by by_contra h; exact hcon ⟨r, hr, h⟩⟩
      have hr2 := hp2.2 r hr
      refine ⟨r, Finset.mem_sdiff.2 ⟨mem_window.2 ⟨⟨hr2.1, ?_⟩, fun s hs =>
        hp2.2 s (htrans _ _ _ hr hs)⟩, fun h => ?_⟩, hr⟩
      · by_contra hcon; exact hr' ⟨by omega, hr2.2⟩
      · rw [mem_window] at h
        have := h.2 p (hsymm _ _ hr); omega
    · obtain ⟨hq4, hq1⟩ := Finset.mem_sdiff.1 hq
      rw [mem_window] at hq4 hq1
      obtain ⟨r, hr, hr'⟩ : ∃ r, c q r ∧ ¬(n ≤ r ∧ r < 2 * n) := by
        by_contra hcon
        exact hq1 ⟨hq4.1, fun r hr => by by_contra h; exact hcon ⟨r, hr, h⟩⟩
      have hr4 := hq4.2 r hr
      refine ⟨r, Finset.mem_sdiff.2 ⟨mem_window.2 ⟨⟨?_, hr4.2⟩, fun s hs =>
        hq4.2 s (htrans _ _ _ hr hs)⟩, fun h => ?_⟩, hr⟩
      · by_contra hcon; exact hr' ⟨hr4.1, by omega⟩
      · rw [mem_window] at h
        have := h.2 q (hsymm _ _ hr); omega
  rw [e4, e2, e24]; omega

/-! ### The identity diagram -/

/-- The identity diagram joins each top point `i` to the bottom point `n + i`: a relation `I` whose
symmetric closure links `p, q < 2n` exactly when `p = q`, `q = p + n`, or `p = q + n`. -/
def IsIdentity (I : ℕ → ℕ → Prop) : Prop :=
  ∀ p q, p < 2 * n → q < 2 * n → (Sym I p q ↔ p = q ∨ q = p + n ∨ p = q + n)

/-- A relation that is an equivalence relation on the points `0, …, 2n - 1`. -/
def IsEquivOn (L : ℕ → ℕ → Prop) : Prop :=
  (∀ p, p < 2 * n → L p p) ∧ (∀ p q, L p q → L q p) ∧ ∀ p q r, L p q → L q r → L p r

/-- The identity diagram is a left identity for every equivalence relation. -/
theorem comp_id_left {I L : ℕ → ℕ → Prop} (hI : IsIdentity (n := n) I) (hL : IsEquivOn (n := n) L)
    {x y : ℕ} (hx : x < 2 * n) (hy : y < 2 * n) : comp n I L x y ↔ L x y := by
  obtain ⟨hrefl, hsymm, htrans⟩ := hL
  let ι : ℕ → ℕ := fun p => if p < n then p else p - n
  have key : ∀ p q, p < 3 * n → q < 3 * n → (conn3 n I L p q ↔ L (ι p) (ι q)) := by
    intro p q hp hq
    constructor
    · intro h
      have : ∀ w, conn3 n I L p w → L (ι p) (ι w) := by
        intro w hw
        induction hw with
        | refl => exact hrefl _ (by simp only [ι]; split_ifs <;> omega)
        | @tail b c _ hbc ih =>
          rcases hbc with ⟨hb, hc, h⟩ | ⟨hb, hc, hb', hc', h⟩
          · have : ι c = ι b := by
              rcases (hI b c hb hc).1 h with h | h | h <;> simp only [ι] <;> split_ifs <;> omega
            rw [this]; exact ih
          · have eb : ι b = b - n := by simp only [ι]; split_ifs <;> omega
            have ec : ι c = c - n := by simp only [ι]; split_ifs <;> omega
            rw [ec]; rw [eb] at ih
            rcases h with h | h
            · exact htrans _ _ _ ih h
            · exact htrans _ _ _ ih (hsymm _ _ h)
      exact this q h
    · intro h
      have hι : ∀ r, r < 3 * n → ι r < 2 * n := fun r hr => by simp only [ι]; split_ifs <;> omega
      have up : ∀ r, r < 3 * n → conn3 n I L r (ι r + n) := by
        intro r hr
        by_cases hrn : r < n
        · have : ι r = r := by simp [ι, hrn]
          rw [this]
          exact .single (Or.inl ⟨by omega, by omega, (hI r (r + n) (by omega) (by omega)).2
            (Or.inr (Or.inl rfl))⟩)
        · have : ι r + n = r := by simp only [ι]; split_ifs; omega
          rw [this]
          exact .refl
      have mid : conn3 n I L (ι p + n) (ι q + n) := by
        refine .single (Or.inr ⟨by omega, by omega, by have := hι p hp; omega,
          by have := hι q hq; omega, ?_⟩)
        simp only [Nat.add_sub_cancel]; exact Or.inl h
      exact ((up p hp).trans mid).trans (conn3_symm (up q hq))
  unfold comp
  rw [key _ _ (outer_lt hx) (outer_lt hy)]
  have : ∀ z, z < 2 * n → ι (outer n z) = z := by
    intro z _; simp only [ι, outer]; split_ifs <;> omega
  rw [this x hx, this y hy]

/-- The identity diagram is a right identity for every equivalence relation. -/
theorem comp_id_right {I L : ℕ → ℕ → Prop} (hI : IsIdentity (n := n) I) (hL : IsEquivOn (n := n) L)
    {x y : ℕ} (hx : x < 2 * n) (hy : y < 2 * n) : comp n L I x y ↔ L x y := by
  obtain ⟨hrefl, hsymm, htrans⟩ := hL
  let ι : ℕ → ℕ := fun p => if p < 2 * n then p else p - n
  have key : ∀ p q, p < 3 * n → q < 3 * n → (conn3 n L I p q ↔ L (ι p) (ι q)) := by
    intro p q hp hq
    constructor
    · intro h
      have : ∀ w, conn3 n L I p w → L (ι p) (ι w) := by
        intro w hw
        induction hw with
        | refl => exact hrefl _ (by simp only [ι]; split_ifs <;> omega)
        | @tail b c _ hbc ih =>
          rcases hbc with ⟨hb, hc, h⟩ | ⟨hb, hc, hb', hc', h⟩
          · have eb : ι b = b := by simp [ι, hb]
            have ec : ι c = c := by simp [ι, hc]
            rw [ec]; rw [eb] at ih
            rcases h with h | h
            · exact htrans _ _ _ ih h
            · exact htrans _ _ _ ih (hsymm _ _ h)
          · rcases (hI (b - n) (c - n) (by omega) (by omega)).1 h with h | h | h
            · have : b = c := by omega
              rw [← this]; exact ih
            · have : ι c = ι b := by simp only [ι]; split_ifs <;> omega
              rw [this]; exact ih
            · have : ι c = ι b := by simp only [ι]; split_ifs <;> omega
              rw [this]; exact ih
      exact this q h
    · intro h
      have hι : ∀ r, r < 3 * n → ι r < 2 * n := fun r hr => by simp only [ι]; split_ifs <;> omega
      have down : ∀ r, r < 3 * n → conn3 n L I (ι r) r := by
        intro r hr
        by_cases hrn : r < 2 * n
        · have : ι r = r := by simp [ι, hrn]
          rw [this]
          exact .refl
        · have : ι r = r - n := by simp [ι, hrn]
          rw [this]
          refine .single (Or.inr ⟨by omega, by omega, by omega, by omega, ?_⟩)
          exact (hI (r - n - n) (r - n) (by omega) (by omega)).2 (Or.inr (Or.inl (by omega)))
      have mid : conn3 n L I (ι p) (ι q) :=
        .single (Or.inl ⟨hι p hp, hι q hq, Or.inl h⟩)
      exact ((conn3_symm (down p hp)).trans mid).trans (down q hq)
  unfold comp
  rw [key _ _ (outer_lt hx) (outer_lt hy)]
  have : ∀ z, z < 2 * n → ι (outer n z) = z := by
    intro z _; simp only [ι, outer]; split_ifs <;> omega
  rw [this x hx, this y hy]

open Classical in
/-- Stacking the identity diagram above a diagram forms no component in the middle row. -/
theorem kappa_id_left {I L : ℕ → ℕ → Prop} (hI : IsIdentity (n := n) I) : kappa n I L = 0 := by
  unfold kappa numMin minSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  exfalso
  rw [mem_window] at hp
  have : conn3 n I L p (p - n) := .single (Or.inl ⟨by omega, by omega,
    (hI p (p - n) (by omega) (by omega)).2 (Or.inr (Or.inr (by omega)))⟩)
  have := hp.2 _ this
  omega

open Classical in
/-- Stacking a diagram above the identity diagram forms no component in the middle row. -/
theorem kappa_id_right {I L : ℕ → ℕ → Prop} (hI : IsIdentity (n := n) I) : kappa n L I = 0 := by
  unfold kappa numMin minSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  exfalso
  rw [mem_window] at hp
  have : conn3 n L I p (p + n) := by
    refine .single (Or.inr ⟨by omega, by omega, by omega, by omega, ?_⟩)
    exact (hI (p - n) (p + n - n) (by omega) (by omega)).2 (Or.inr (Or.inl (by omega)))
  have := hp.2 _ this
  omega

/-! ### Dependence on the points of the diagrams -/

/-- The picture depends only on the relations among the points `0, …, 2n - 1`. -/
theorem link3_congr {L₁ L₂ L₁' L₂' : ℕ → ℕ → Prop}
    (h₁ : ∀ x y, x < 2 * n → y < 2 * n → (L₁ x y ↔ L₁' x y))
    (h₂ : ∀ x y, x < 2 * n → y < 2 * n → (L₂ x y ↔ L₂' x y)) (p q : ℕ) :
    link3 n L₁ L₂ p q ↔ link3 n L₁' L₂' p q := by
  unfold link3 Sym
  constructor
  · rintro (⟨hp, hq, h | h⟩ | ⟨hp, hq, hp', hq', h | h⟩)
    · exact Or.inl ⟨hp, hq, Or.inl ((h₁ p q hp hq).1 h)⟩
    · exact Or.inl ⟨hp, hq, Or.inr ((h₁ q p hq hp).1 h)⟩
    · exact Or.inr ⟨hp, hq, hp', hq', Or.inl ((h₂ _ _ (by omega) (by omega)).1 h)⟩
    · exact Or.inr ⟨hp, hq, hp', hq', Or.inr ((h₂ _ _ (by omega) (by omega)).1 h)⟩
  · rintro (⟨hp, hq, h | h⟩ | ⟨hp, hq, hp', hq', h | h⟩)
    · exact Or.inl ⟨hp, hq, Or.inl ((h₁ p q hp hq).2 h)⟩
    · exact Or.inl ⟨hp, hq, Or.inr ((h₁ q p hq hp).2 h)⟩
    · exact Or.inr ⟨hp, hq, hp', hq', Or.inl ((h₂ _ _ (by omega) (by omega)).2 h)⟩
    · exact Or.inr ⟨hp, hq, hp', hq', Or.inr ((h₂ _ _ (by omega) (by omega)).2 h)⟩

theorem conn3_congr {L₁ L₂ L₁' L₂' : ℕ → ℕ → Prop}
    (h₁ : ∀ x y, x < 2 * n → y < 2 * n → (L₁ x y ↔ L₁' x y))
    (h₂ : ∀ x y, x < 2 * n → y < 2 * n → (L₂ x y ↔ L₂' x y)) :
    conn3 n L₁ L₂ = conn3 n L₁' L₂' := by
  unfold conn3
  congr 1
  funext p q
  exact propext (link3_congr h₁ h₂ p q)

/-- The stacked diagram and the number of components formed depend only on the relations among the
points `0, …, 2n - 1`. -/
theorem comp_congr {L₁ L₂ L₁' L₂' : ℕ → ℕ → Prop}
    (h₁ : ∀ x y, x < 2 * n → y < 2 * n → (L₁ x y ↔ L₁' x y))
    (h₂ : ∀ x y, x < 2 * n → y < 2 * n → (L₂ x y ↔ L₂' x y)) :
    comp n L₁ L₂ = comp n L₁' L₂' := by
  unfold comp; rw [conn3_congr h₁ h₂]

theorem kappa_congr {L₁ L₂ L₁' L₂' : ℕ → ℕ → Prop}
    (h₁ : ∀ x y, x < 2 * n → y < 2 * n → (L₁ x y ↔ L₁' x y))
    (h₂ : ∀ x y, x < 2 * n → y < 2 * n → (L₂ x y ↔ L₂' x y)) :
    kappa n L₁ L₂ = kappa n L₁' L₂' := by
  unfold kappa; rw [conn3_congr h₁ h₂]

/-- The length of a filtered range is the number of points of the range that pass the filter. -/
theorem length_filter_range (k : ℕ) (Q : ℕ → Bool) :
    ((List.range k).filter Q).length = ((Finset.range k).filter fun j => Q j = true).card := by
  rw [Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.coe_card]
  simp

end Catalogue.Properties.DiagramStacking
