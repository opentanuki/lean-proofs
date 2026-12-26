import OpenTanuki.FloatingPoint.Basic

/-! # Monomials in scale parameters

The error analysis of a homogeneous program bounds each wire by a monomial in a few positive real
scale parameters `s₀, s₁, ...`, such as the norms of the inputs. A monomial is the list `d` of its
integer exponents, and `mono s d := s₀ ^ d₀ * s₁ ^ d₁ * ...`, where missing exponents are zero.
When each scale lies in an interval `[lo k, hi k]` with `0 < lo k`, the rational number
`maxMono lo hi d` bounds `mono s d` from above (`mono_le_maxMono`). It turns a bound by one monomial
into a bound by another: `mono s d ≤ maxMono lo hi (dsub d e) * mono s e` (`mono_le_conv`).
-/

namespace OpenTanuki.FloatingPoint

/-- The sum of two exponent lists, with missing exponents read as zero. -/
def dadd : List ℤ → List ℤ → List ℤ
  | a :: as, b :: bs => (a + b) :: dadd as bs
  | [], bs => bs
  | as, [] => as

/-- The negated exponent list. -/
def dneg (d : List ℤ) : List ℤ := d.map (fun a => -a)

/-- The difference of two exponent lists. -/
def dsub (d e : List ℤ) : List ℤ := dadd d (dneg e)

/-- The monomial `s₀ ^ d₀ * s₁ ^ d₁ * ...` with the exponents `d`. -/
noncomputable def mono : List ℝ → List ℤ → ℝ
  | x :: xs, a :: as => x ^ a * mono xs as
  | _, _ => 1

/-- The largest value of the monomial with exponents `d` when each scale `s k` lies in
`[lo k, hi k]`. -/
def maxMono : List ℚ → List ℚ → List ℤ → ℚ
  | l :: ls, h :: hs, a :: as => (if 0 ≤ a then h ^ a else l ^ a) * maxMono ls hs as
  | _, _, _ => 1

/-- The scales `s` lie in the intervals `[lo k, hi k]` with `0 < lo k`. -/
inductive InBox : List ℚ → List ℚ → List ℝ → Prop
  | nil : InBox [] [] []
  | cons {l h : ℚ} {x : ℝ} {ls hs : List ℚ} {xs : List ℝ} :
      0 < l → (l : ℝ) ≤ x → x ≤ h → InBox ls hs xs → InBox (l :: ls) (h :: hs) (x :: xs)

/-- A scale between two powers of two lies in the interval they bound. -/
theorem InBox.cons_zpow {e f : ℤ} {x : ℝ} {ls hs : List ℚ} {xs : List ℝ} (h1 : (2 : ℝ) ^ e ≤ x)
    (h2 : x ≤ (2 : ℝ) ^ f) (rest : InBox ls hs xs) :
    InBox (((2 : ℚ) ^ e) :: ls) (((2 : ℚ) ^ f) :: hs) (x :: xs) :=
  .cons (zpow_pos (by norm_num) e) (by push_cast; exact h1) (by push_cast; exact h2) rest

theorem mono_nil (d : List ℤ) : mono [] d = 1 := by cases d <;> rfl

theorem mono_nil_right (s : List ℝ) : mono s [] = 1 := by cases s <;> rfl

theorem maxMono_nil_right (lo hi : List ℚ) : maxMono lo hi [] = 1 := by
  cases lo <;> cases hi <;> rfl

theorem InBox.pos {lo hi : List ℚ} {s : List ℝ} (h : InBox lo hi s) : ∀ x ∈ s, 0 < x := by
  induction h with
  | nil => simp
  | cons hl hlx _ _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact lt_of_lt_of_le (by exact_mod_cast hl) hlx
    · exact ih y hy

theorem mono_pos {s : List ℝ} (hs : ∀ x ∈ s, 0 < x) (d : List ℤ) : 0 < mono s d := by
  induction s generalizing d with
  | nil => rw [mono_nil]; norm_num
  | cons x xs ih =>
    cases d with
    | nil => rw [mono_nil_right]; norm_num
    | cons a as =>
      have hx := hs x (by simp)
      have := ih (fun y hy => hs y (by simp [hy])) as
      simp only [mono]; positivity

theorem mono_dadd {s : List ℝ} (hs : ∀ x ∈ s, 0 < x) (d e : List ℤ) :
    mono s (dadd d e) = mono s d * mono s e := by
  induction s generalizing d e with
  | nil => simp [mono_nil]
  | cons x xs ih =>
    have hx := hs x (by simp)
    have hxs : ∀ y ∈ xs, 0 < y := fun y hy => hs y (by simp [hy])
    cases d with
    | nil => simp [dadd, mono_nil_right]
    | cons a as =>
      cases e with
      | nil => simp [dadd, mono_nil_right]
      | cons b bs =>
        simp only [dadd, mono, ih hxs, zpow_add₀ hx.ne']
        ring

theorem mono_dneg {s : List ℝ} (hs : ∀ x ∈ s, 0 < x) (d : List ℤ) :
    mono s (dneg d) = (mono s d)⁻¹ := by
  induction s generalizing d with
  | nil => simp [mono_nil]
  | cons x xs ih =>
    have hxs : ∀ y ∈ xs, 0 < y := fun y hy => hs y (by simp [hy])
    cases d with
    | nil => simp [dneg, mono_nil_right]
    | cons a as =>
      have := ih hxs as
      simp only [dneg, List.map_cons, mono] at this ⊢
      rw [this, zpow_neg, mul_inv]

theorem mono_dsub {s : List ℝ} (hs : ∀ x ∈ s, 0 < x) (d e : List ℤ) :
    mono s (dsub d e) = mono s d / mono s e := by
  rw [dsub, mono_dadd hs, mono_dneg hs, div_eq_mul_inv]

theorem maxMono_pos {lo hi : List ℚ} {s : List ℝ} (h : InBox lo hi s) (d : List ℤ) :
    0 < maxMono lo hi d := by
  induction h generalizing d with
  | nil => cases d <;> simp [maxMono]
  | @cons l h' x ls hs xs hl hlx hxh _ ih =>
    cases d with
    | nil => simp [maxMono]
    | cons a as =>
      have hh : (0 : ℚ) < h' := by
        have : (0 : ℝ) < h' := lt_of_lt_of_le (lt_of_lt_of_le (by exact_mod_cast hl) hlx) hxh
        exact_mod_cast this
      have := ih as
      simp only [maxMono]
      split_ifs
      · exact mul_pos (zpow_pos hh a) this
      · exact mul_pos (zpow_pos hl a) this

theorem zpow_le_of_mem {l h x : ℝ} (hl : 0 < l) (hlx : l ≤ x) (hxh : x ≤ h) (a : ℤ) :
    x ^ a ≤ if 0 ≤ a then h ^ a else l ^ a := by
  split_ifs with ha
  · exact zpow_le_zpow_left₀ ha (hl.le.trans hlx) hxh
  · have hx : 0 < x := hl.trans_le hlx
    have h1 : l ^ (-a) ≤ x ^ (-a) := zpow_le_zpow_left₀ (by omega) hl.le hlx
    rw [zpow_neg, zpow_neg] at h1
    have := inv_anti₀ (by positivity) h1
    rwa [inv_inv, inv_inv] at this

/-- On the box, a monomial is at most its largest value. -/
theorem mono_le_maxMono {lo hi : List ℚ} {s : List ℝ} (h : InBox lo hi s) (d : List ℤ) :
    mono s d ≤ maxMono lo hi d := by
  induction h generalizing d with
  | nil => cases d <;> simp [maxMono, mono_nil]
  | @cons l h' x ls hs xs hl hlx hxh hrest ih =>
    cases d with
    | nil => simp [maxMono, mono_nil_right]
    | cons a as =>
      have hl' : (0 : ℝ) < l := by exact_mod_cast hl
      have h1 := zpow_le_of_mem hl' hlx hxh a
      have h2 := ih as
      have h4 := mono_pos (hrest.pos) as
      simp only [mono, maxMono]
      push_cast
      have h5 : (0 : ℝ) ≤ if 0 ≤ a then (h' : ℝ) ^ a else (l : ℝ) ^ a := by
        have hh : (0 : ℝ) < h' := lt_of_lt_of_le (hl'.trans_le hlx) hxh
        split_ifs
        · exact (zpow_pos hh a).le
        · exact (zpow_pos hl' a).le
      have h6 : ((if 0 ≤ a then h' ^ a else l ^ a : ℚ) : ℝ) =
          if 0 ≤ a then (h' : ℝ) ^ a else (l : ℝ) ^ a := by
        split_ifs <;> push_cast <;> rfl
      rw [h6]
      exact mul_le_mul h1 h2 h4.le h5

/-- A bound by the monomial `d` becomes a bound by the monomial `e` at the cost of the factor
`maxMono lo hi (dsub d e)`. -/
theorem mono_le_conv {lo hi : List ℚ} {s : List ℝ} (h : InBox lo hi s) (d e : List ℤ) :
    mono s d ≤ (maxMono lo hi (dsub d e) : ℝ) * mono s e := by
  have hs := h.pos
  have he := mono_pos hs e
  have := mono_le_maxMono h (dsub d e)
  rw [mono_dsub hs, div_le_iff₀ he] at this
  exact this

end OpenTanuki.FloatingPoint
