import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Profile checks: closure of pair tables and the strip recurrence

**Closure of a table.** Let `t` be a table of lower bounds `t(i, j)`, `i < r`, `j < c`, for a
quantity `R(i, j)` that is nondecreasing and concave in each index, so that its successive
increments do not increase. If `B` is a lower bound along a column, then for `0 < i ≤ k`

`R(i) ≥ B(i - 1) + max(0, max_{k ≥ i} ⌈(B(k) - B(i - 1)) / (k - i + 1)⌉)`,

since the first increment dominates the mean of the increments up to `k`. A *sweep* of a column
replaces its entries in increasing order of `i` by the right side, with `B(i - 1)` already
replaced (`sweepColumn`). A round sweeps all columns and then all rows (`closeRound`), and the
closure repeats rounds until the table no longer changes (`closeTable`). Every sweep only raises
entries and never beyond the largest entry, so the closure stops after at most `r c M + 1` rounds
when `M` is the largest entry. The closed table `u` satisfies `t ≤ u` and the two closure
inequalities `u(i - 1, j) + ⌈(u(k, j) - u(i - 1, j)) / (k - i + 1)⌉ ≤ u(i, j)` and its transpose
(`closeTable_ge`, `closeTable_row`, `closeTable_col`).

**The strip recurrence.** A `StripSystem` consists of three increasing lists of retained widths
(the *nodes* of the three modes), a base pair bound `pair i j a b` for modes `i < j` at widths
`a, b`, and a seed bound at each box of widths. For the direction `i`, the table of the two other
modes `j < k` is the closure of the base pair bounds at their nodes. The rank bound at a state
`(c₀, c₁, c₂)` of node indices is the largest of the seed at its box and, for each mode `i` with
`c_i > 0`, the rank bound at the preceding state in mode `i` plus the width step in mode `i` times
the closed table entry of the other two modes (`StripSystem.rank`). The value of the system is the
rank bound at the last state (`StripSystem.value`). Any path of steps from a state to the last
state gives a lower bound for the value (`StripSystem.seed_le_rank`, `StripSystem.rank_step₀` and
its companions).
-/

namespace OpenTanuki.Additivity.ExplicitPair.ProfileCheck

open Finset

/-! ## Sweeps -/

/-- One sweep of a column `x` of length `len`: entry `0` is kept, and entry `i + 1` becomes
`s + max_{i + 1 ≤ k < len} ⌈(x(k) - s) / (k - i)⌉`, where `s` is the new entry `i`. -/
def sweepColumn (len : ℕ) (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => x 0
  | i + 1 =>
    let s := sweepColumn len x i
    s + maxList ((List.range' (i + 1) (len - (i + 1))).map fun k => ceilDiv (x k - s) (k - i))

/-- A sweep of every column of a table with `r` rows. -/
def sweepRows (r : ℕ) (t : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := fun i j => sweepColumn r (fun k => t k j) i

/-- A sweep of every row of a table with `c` columns. -/
def sweepCols (c : ℕ) (t : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := fun i j => sweepColumn c (fun k => t i k) j

/-- One round of the closure: a sweep of every column, then of every row. -/
def closeRound (r c : ℕ) (t : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := sweepCols c (sweepRows r t)

/-- The entries of `t` with `i < r` and `j < c`, stored in a list of rows and read back. This is
`t` on the table and `0` outside, and it makes the evaluation of later rounds efficient. -/
def materialize (r c : ℕ) (t : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ :=
  let rows := (List.range r).map fun i => (List.range c).map fun j => t i j
  fun i j => (rows.getD i []).getD j 0

/-- `fuel` rounds of the closure, stopping at the first round that changes no entry of the
table. -/
def closeIter (r c : ℕ) : ℕ → (ℕ → ℕ → ℕ) → (ℕ → ℕ → ℕ)
  | 0, t => t
  | fuel + 1, t =>
    let t' := materialize r c (closeRound r c t)
    if ∀ i < r, ∀ j < c, t' i j = t i j then t' else closeIter r c fuel t'

/-- The largest entry of a table with `r` rows and `c` columns. -/
def tableMax (r c : ℕ) (t : ℕ → ℕ → ℕ) : ℕ :=
  maxList ((List.range r).flatMap fun i => (List.range c).map fun j => t i j)

/-- The closure of a table with `r` rows and `c` columns: rounds are repeated until no entry
changes, which happens within `r c M + 1` rounds for the largest entry `M`. -/
def closeTable (r c : ℕ) (t : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ :=
  closeIter r c (r * c * tableMax r c t + 1) t

/-! ## Properties of a sweep -/

theorem materialize_apply {r c : ℕ} (t : ℕ → ℕ → ℕ) {i j : ℕ} (hi : i < r) (hj : j < c) :
    materialize r c t i j = t i j := by
  simp [materialize, List.getD_eq_getElem?_getD, hi, hj]

theorem sweepColumn_succ (len : ℕ) (x : ℕ → ℕ) (i : ℕ) :
    sweepColumn len x (i + 1) = sweepColumn len x i +
      maxList ((List.range' (i + 1) (len - (i + 1))).map fun k =>
        ceilDiv (x k - sweepColumn len x i) (k - i)) := rfl

/-- A sweep depends only on the entries of the column. -/
theorem sweepColumn_congr {len : ℕ} {x y : ℕ → ℕ} (h : ∀ k < len, x k = y k) :
    ∀ i < len, sweepColumn len x i = sweepColumn len y i := by
  intro i
  induction i with
  | zero => intro hi; exact h 0 hi
  | succ i ih =>
    intro hi
    rw [sweepColumn_succ, sweepColumn_succ, ih (by omega)]
    congr 2
    refine List.map_congr_left fun k hk => ?_
    rw [List.mem_range'_1] at hk
    rw [h k (by omega)]

/-- The sweep step: for `i + 1 ≤ k < len`, the new entry `i + 1` is at least
`s + ⌈(x(k) - s) / (k - i)⌉`, where `s` is the new entry `i`. -/
theorem sweepColumn_step {len : ℕ} (x : ℕ → ℕ) {i k : ℕ} (hik : i + 1 ≤ k) (hk : k < len) :
    sweepColumn len x i + ceilDiv (x k - sweepColumn len x i) (k - i) ≤
      sweepColumn len x (i + 1) := by
  rw [sweepColumn_succ]
  refine Nat.add_le_add_left ?_ _
  apply le_maxList_of_mem
  refine List.mem_map.2 ⟨k, ?_, rfl⟩
  rw [List.mem_range'_1]
  omega

/-- A sweep only raises entries. -/
theorem le_sweepColumn {len : ℕ} (x : ℕ → ℕ) {i : ℕ} (hi : i < len) :
    x i ≤ sweepColumn len x i := by
  cases i with
  | zero => exact le_rfl
  | succ i =>
    have := sweepColumn_step x (le_refl (i + 1)) hi
    rw [show i + 1 - i = 1 by omega, ceilDiv_one] at this
    omega

/-- A sweep keeps the entries below any bound of the column. -/
theorem sweepColumn_le {len : ℕ} {x : ℕ → ℕ} {M : ℕ} (h : ∀ k < len, x k ≤ M) :
    ∀ i < len, sweepColumn len x i ≤ M := by
  intro i
  induction i with
  | zero => intro hi; exact h 0 hi
  | succ i ih =>
    intro hi
    have hs := ih (by omega)
    rw [sweepColumn_succ]
    have : maxList ((List.range' (i + 1) (len - (i + 1))).map fun k =>
        ceilDiv (x k - sweepColumn len x i) (k - i)) ≤ M - sweepColumn len x i := by
      refine maxList_le fun v hv => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv
      rw [List.mem_range'_1] at hk
      exact le_trans (ceilDiv_le_self _ (by omega)) (Nat.sub_le_sub_right (h k (by omega)) _)
    omega

/-- If a sweep changes no entry of a column, the column satisfies the closure inequality
`x(i) + ⌈(x(k) - x(i)) / (k - i)⌉ ≤ x(i + 1)` for `i + 1 ≤ k < len`. -/
theorem closure_of_sweepColumn_eq {len : ℕ} {x : ℕ → ℕ}
    (h : ∀ i < len, sweepColumn len x i = x i) {i k : ℕ} (hik : i + 1 ≤ k) (hk : k < len) :
    x i + ceilDiv (x k - x i) (k - i) ≤ x (i + 1) := by
  have := sweepColumn_step x hik hk
  rwa [h i (by omega), h (i + 1) (by omega)] at this

/-! ## Properties of a round -/

section Round

variable {r c : ℕ}

theorem le_sweepRows (t : ℕ → ℕ → ℕ) {i j : ℕ} (hi : i < r) : t i j ≤ sweepRows r t i j :=
  le_sweepColumn (fun k => t k j) hi

theorem le_sweepCols (t : ℕ → ℕ → ℕ) {i j : ℕ} (hj : j < c) : t i j ≤ sweepCols c t i j :=
  le_sweepColumn (fun k => t i k) hj

theorem le_closeRound (t : ℕ → ℕ → ℕ) {i j : ℕ} (hi : i < r) (hj : j < c) :
    t i j ≤ closeRound r c t i j :=
  le_trans (le_sweepRows t hi) (le_sweepCols _ hj)

theorem closeRound_le {t : ℕ → ℕ → ℕ} {M : ℕ} (h : ∀ i < r, ∀ j < c, t i j ≤ M) :
    ∀ i < r, ∀ j < c, closeRound r c t i j ≤ M := by
  intro i hi j hj
  refine sweepColumn_le (fun k hk => ?_) j hj
  exact sweepColumn_le (fun k' hk' => h k' hk' k hk) i hi

/-- A round depends only on the entries of the table. -/
theorem closeRound_congr {t t' : ℕ → ℕ → ℕ} (h : ∀ i < r, ∀ j < c, t i j = t' i j) :
    ∀ i < r, ∀ j < c, closeRound r c t i j = closeRound r c t' i j := by
  intro i hi j hj
  refine sweepColumn_congr (fun k hk => ?_) j hj
  exact sweepColumn_congr (fun k' hk' => h k' hk' k hk) i hi

/-- If a round changes no entry, then neither the sweep of the columns nor the sweep of the rows
changes an entry. -/
theorem sweeps_eq_of_closeRound_eq {t : ℕ → ℕ → ℕ}
    (h : ∀ i < r, ∀ j < c, closeRound r c t i j = t i j) :
    (∀ i < r, ∀ j < c, sweepRows r t i j = t i j) ∧
      (∀ i < r, ∀ j < c, sweepCols c t i j = t i j) := by
  have hrows : ∀ i < r, ∀ j < c, sweepRows r t i j = t i j := by
    intro i hi j hj
    have h1 := le_sweepRows (r := r) t (j := j) hi
    have h2 := le_sweepCols (c := c) (sweepRows r t) (i := i) hj
    have h3 := h i hi j hj
    unfold closeRound at h3
    omega
  refine ⟨hrows, fun i hi j hj => ?_⟩
  have h3 := h i hi j hj
  unfold closeRound at h3
  rw [← h3]
  exact sweepColumn_congr (fun k hk => (hrows i hi k hk).symm) j hj

/-- The sum of the entries of a table with `r` rows and `c` columns. -/
def tableSum (r c : ℕ) (t : ℕ → ℕ → ℕ) : ℕ := ∑ i ∈ range r, ∑ j ∈ range c, t i j

theorem tableSum_le {t : ℕ → ℕ → ℕ} {M : ℕ} (h : ∀ i < r, ∀ j < c, t i j ≤ M) :
    tableSum r c t ≤ r * c * M := by
  unfold tableSum
  calc ∑ i ∈ range r, ∑ j ∈ range c, t i j ≤ ∑ _i ∈ range r, ∑ _j ∈ range c, M :=
        sum_le_sum fun i hi => sum_le_sum fun j hj => h i (mem_range.1 hi) j (mem_range.1 hj)
    _ = r * c * M := by simp [mul_assoc]

theorem tableSum_lt {t t' : ℕ → ℕ → ℕ} (hle : ∀ i < r, ∀ j < c, t i j ≤ t' i j)
    (hne : ¬ ∀ i < r, ∀ j < c, t' i j = t i j) : tableSum r c t < tableSum r c t' := by
  push Not at hne
  obtain ⟨i, hi, j, hj, hij⟩ := hne
  unfold tableSum
  refine sum_lt_sum (fun i' hi' => sum_le_sum fun j' hj' =>
    hle i' (mem_range.1 hi') j' (mem_range.1 hj')) ⟨i, mem_range.2 hi, ?_⟩
  exact sum_lt_sum (fun j' hj' => hle i hi j' (mem_range.1 hj'))
    ⟨j, mem_range.2 hj, lt_of_le_of_ne (hle i hi j hj) (Ne.symm hij)⟩

/-- Rounds of the closure only raise entries. -/
theorem le_closeIter : ∀ (fuel : ℕ) (t : ℕ → ℕ → ℕ), ∀ i < r, ∀ j < c,
    t i j ≤ closeIter r c fuel t i j := by
  intro fuel
  induction fuel with
  | zero => intro t i _ j _; exact le_rfl
  | succ fuel ih =>
    intro t i hi j hj
    simp only [closeIter]
    have h1 : t i j ≤ materialize r c (closeRound r c t) i j := by
      rw [materialize_apply _ hi hj]; exact le_closeRound t hi hj
    split_ifs
    · exact h1
    · exact le_trans h1 (ih _ i hi j hj)

/-- If the entries of `t` are at most `M` and the fuel exceeds `r c M` minus the sum of the
entries, the rounds stop at a table that a further round does not change. -/
theorem closeIter_stable : ∀ (fuel : ℕ) (t : ℕ → ℕ → ℕ) (M : ℕ),
    (∀ i < r, ∀ j < c, t i j ≤ M) → r * c * M < tableSum r c t + fuel →
    ∀ i < r, ∀ j < c, closeRound r c (closeIter r c fuel t) i j = closeIter r c fuel t i j := by
  intro fuel
  induction fuel with
  | zero =>
    intro t M hM hlt
    have := tableSum_le hM
    omega
  | succ fuel ih =>
    intro t M hM hlt
    simp only [closeIter]
    set t' := materialize r c (closeRound r c t) with ht'
    have ht'_eq : ∀ i < r, ∀ j < c, t' i j = closeRound r c t i j :=
      fun i hi j hj => materialize_apply _ hi hj
    split_ifs with hs
    · intro i hi j hj
      rw [closeRound_congr hs i hi j hj, ht'_eq i hi j hj]
    · have hle : ∀ i < r, ∀ j < c, t i j ≤ t' i j := fun i hi j hj => by
        rw [ht'_eq i hi j hj]; exact le_closeRound t hi hj
      have hM' : ∀ i < r, ∀ j < c, t' i j ≤ M := fun i hi j hj => by
        rw [ht'_eq i hi j hj]; exact closeRound_le hM i hi j hj
      have := tableSum_lt hle hs
      exact ih t' M hM' (by omega)

end Round

/-! ## Properties of the closure -/

theorem le_tableMax {r c : ℕ} (t : ℕ → ℕ → ℕ) {i j : ℕ} (hi : i < r) (hj : j < c) :
    t i j ≤ tableMax r c t :=
  le_maxList_of_mem (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
    List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩)

/-- The closure only raises entries. -/
theorem closeTable_ge {r c : ℕ} (t : ℕ → ℕ → ℕ) {i j : ℕ} (hi : i < r) (hj : j < c) :
    t i j ≤ closeTable r c t i j :=
  le_closeIter _ t i hi j hj

/-- A round does not change the closed table. -/
theorem closeRound_closeTable {r c : ℕ} (t : ℕ → ℕ → ℕ) :
    ∀ i < r, ∀ j < c, closeRound r c (closeTable r c t) i j = closeTable r c t i j :=
  closeIter_stable _ t (tableMax r c t) (fun i hi j hj => le_tableMax t hi hj) (by omega)

/-- The closure inequality along the first index: for `0 < i ≤ k < r` and `j < c`, the closed
table `u` satisfies `u(i - 1, j) + ⌈(u(k, j) - u(i - 1, j)) / (k - i + 1)⌉ ≤ u(i, j)`. -/
theorem closeTable_row {r c : ℕ} (t : ℕ → ℕ → ℕ) {i j k : ℕ} (hi : 0 < i) (hik : i ≤ k)
    (hk : k < r) (hj : j < c) :
    closeTable r c t (i - 1) j +
        ceilDiv (closeTable r c t k j - closeTable r c t (i - 1) j) (k - i + 1) ≤
      closeTable r c t i j := by
  have hrows := (sweeps_eq_of_closeRound_eq (r := r) (c := c) (closeRound_closeTable t)).1
  have := closure_of_sweepColumn_eq (len := r) (x := fun k => closeTable r c t k j)
    (fun i' hi' => hrows i' hi' j hj) (i := i - 1) (k := k) (by omega) hk
  rwa [show i - 1 + 1 = i by omega, show k - (i - 1) = k - i + 1 by omega] at this

/-- The closure inequality along the second index: for `0 < j ≤ k < c` and `i < r`, the closed
table `u` satisfies `u(i, j - 1) + ⌈(u(i, k) - u(i, j - 1)) / (k - j + 1)⌉ ≤ u(i, j)`. -/
theorem closeTable_col {r c : ℕ} (t : ℕ → ℕ → ℕ) {i j k : ℕ} (hj : 0 < j) (hjk : j ≤ k)
    (hk : k < c) (hi : i < r) :
    closeTable r c t i (j - 1) +
        ceilDiv (closeTable r c t i k - closeTable r c t i (j - 1)) (k - j + 1) ≤
      closeTable r c t i j := by
  have hcols := (sweeps_eq_of_closeRound_eq (r := r) (c := c) (closeRound_closeTable t)).2
  have := closure_of_sweepColumn_eq (len := c) (x := fun k => closeTable r c t i k)
    (fun j' hj' => hcols i hi j' hj') (i := j - 1) (k := k) (by omega) hk
  rwa [show j - 1 + 1 = j by omega, show k - (j - 1) = k - j + 1 by omega] at this

/-- Closed tables are nondecreasing along the first index. -/
theorem closeTable_row_mono {r c : ℕ} (t : ℕ → ℕ → ℕ) {i j : ℕ} (hi : 0 < i) (hir : i < r)
    (hj : j < c) : closeTable r c t (i - 1) j ≤ closeTable r c t i j := by
  have := closeTable_row t hi le_rfl hir hj
  rw [show i - i + 1 = 1 by omega, ceilDiv_one] at this
  omega

/-- Closed tables are nondecreasing along the second index. -/
theorem closeTable_col_mono {r c : ℕ} (t : ℕ → ℕ → ℕ) {i j : ℕ} (hj : 0 < j) (hjc : j < c)
    (hi : i < r) : closeTable r c t i (j - 1) ≤ closeTable r c t i j := by
  have := closeTable_col t hj le_rfl hjc hi
  rw [show j - j + 1 = 1 by omega, ceilDiv_one] at this
  omega

/-! ## The strip recurrence -/

/-- A strip system: the retained widths `nodes i` of each mode `i < 3` in increasing order, the
base pair bound `pair i j a b` for the modes `i < j` at widths `a` and `b`, and the seed bound
`seed w₀ w₁ w₂` at the box of widths `(w₀, w₁, w₂)`. -/
structure StripSystem where
  /-- The retained widths of each mode, in increasing order. -/
  nodes : ℕ → List ℕ
  /-- The base pair bound for modes `i < j` at widths `a` and `b`. -/
  pair : ℕ → ℕ → ℕ → ℕ → ℕ
  /-- The seed bound at a box of widths. -/
  seed : ℕ → ℕ → ℕ → ℕ

/-- The first of the two modes other than `i`. -/
def otherFst (i : ℕ) : ℕ := if i = 0 then 1 else 0

/-- The second of the two modes other than `i`. -/
def otherSnd (i : ℕ) : ℕ := if i = 2 then 1 else 2

namespace StripSystem

variable (S : StripSystem)

/-- The number of nodes of mode `i`. -/
def size (i : ℕ) : ℕ := (S.nodes i).length

/-- The node `x` of mode `i`, the retained width at index `x`. -/
def node (i x : ℕ) : ℕ := (S.nodes i).getD x 0

/-- The step from node `x - 1` to node `x` of mode `i`. -/
def len (i x : ℕ) : ℕ := S.node i x - S.node i (x - 1)

/-- The base table of direction `i`: the pair bounds of the two other modes at their nodes. -/
def base (i : ℕ) : ℕ → ℕ → ℕ := fun x y =>
  S.pair (otherFst i) (otherSnd i) (S.node (otherFst i) x) (S.node (otherSnd i) y)

/-- The closed table of direction `i`. -/
def table (i : ℕ) : ℕ → ℕ → ℕ :=
  closeTable (S.size (otherFst i)) (S.size (otherSnd i)) (S.base i)

/-- The rank bound at the state `(c₀, c₁, c₂)` of node indices: the largest of the seed at its box
and, for each mode `i` with `c_i > 0`, the rank bound at the preceding state in mode `i` plus the
width step in mode `i` times the closed table entry of the two other modes. -/
def rank : ℕ → ℕ → ℕ → ℕ
  | c₀, c₁, c₂ =>
    max (max (max (S.seed (S.node 0 c₀) (S.node 1 c₁) (S.node 2 c₂))
      (if c₀ = 0 then 0 else rank (c₀ - 1) c₁ c₂ + S.len 0 c₀ * S.table 0 c₁ c₂))
      (if c₁ = 0 then 0 else rank c₀ (c₁ - 1) c₂ + S.len 1 c₁ * S.table 1 c₀ c₂))
      (if c₂ = 0 then 0 else rank c₀ c₁ (c₂ - 1) + S.len 2 c₂ * S.table 2 c₀ c₁)
termination_by c₀ c₁ c₂ => c₀ + c₁ + c₂
decreasing_by all_goals omega

/-- The value of the system: the rank bound at the last state. -/
def value : ℕ := S.rank (S.size 0 - 1) (S.size 1 - 1) (S.size 2 - 1)

theorem rank_eq (c₀ c₁ c₂ : ℕ) : S.rank c₀ c₁ c₂ =
    max (max (max (S.seed (S.node 0 c₀) (S.node 1 c₁) (S.node 2 c₂))
      (if c₀ = 0 then 0 else S.rank (c₀ - 1) c₁ c₂ + S.len 0 c₀ * S.table 0 c₁ c₂))
      (if c₁ = 0 then 0 else S.rank c₀ (c₁ - 1) c₂ + S.len 1 c₁ * S.table 1 c₀ c₂))
      (if c₂ = 0 then 0 else S.rank c₀ c₁ (c₂ - 1) + S.len 2 c₂ * S.table 2 c₀ c₁) := by
  rw [rank]

/-- The rank bound at a state is at least the seed at its box. -/
theorem seed_le_rank (c₀ c₁ c₂ : ℕ) :
    S.seed (S.node 0 c₀) (S.node 1 c₁) (S.node 2 c₂) ≤ S.rank c₀ c₁ c₂ := by
  rw [rank_eq]
  omega

/-- A step in mode `0`. -/
theorem rank_step₀ (c₀ c₁ c₂ : ℕ) :
    S.rank c₀ c₁ c₂ + S.len 0 (c₀ + 1) * S.table 0 c₁ c₂ ≤ S.rank (c₀ + 1) c₁ c₂ := by
  conv_rhs => rw [rank_eq]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  omega

/-- A step in mode `1`. -/
theorem rank_step₁ (c₀ c₁ c₂ : ℕ) :
    S.rank c₀ c₁ c₂ + S.len 1 (c₁ + 1) * S.table 1 c₀ c₂ ≤ S.rank c₀ (c₁ + 1) c₂ := by
  conv_rhs => rw [rank_eq]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  omega

/-- A step in mode `2`. -/
theorem rank_step₂ (c₀ c₁ c₂ : ℕ) :
    S.rank c₀ c₁ c₂ + S.len 2 (c₂ + 1) * S.table 2 c₀ c₁ ≤ S.rank c₀ c₁ (c₂ + 1) := by
  conv_rhs => rw [rank_eq]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  omega

/-- Two strip systems with the same nodes and pair bounds have the same base tables. -/
theorem base_congr {S S' : StripSystem} (hn : S.nodes = S'.nodes) (hp : S.pair = S'.pair)
    (i : ℕ) : S.base i = S'.base i := by
  funext x y
  simp only [base, node, hn, hp]

/-- Two strip systems with the same nodes and pair bounds have the same closed tables. -/
theorem table_congr {S S' : StripSystem} (hn : S.nodes = S'.nodes) (hp : S.pair = S'.pair)
    (i : ℕ) : S.table i = S'.table i := by
  unfold table
  rw [base_congr hn hp]
  simp only [size, hn]

/-- A larger seed gives a larger rank bound at every state. -/
theorem rank_mono {S S' : StripSystem} (hn : S.nodes = S'.nodes) (hp : S.pair = S'.pair)
    (hs : ∀ a b c, S.seed a b c ≤ S'.seed a b c) :
    ∀ c₀ c₁ c₂, S.rank c₀ c₁ c₂ ≤ S'.rank c₀ c₁ c₂ := by
  have hnode : S.node = S'.node := by funext i x; simp [node, hn]
  have hlen : S.len = S'.len := by funext i x; simp [len, hnode]
  have ht := table_congr hn hp
  intro c₀ c₁ c₂
  induction h : c₀ + c₁ + c₂ using Nat.strong_induction_on generalizing c₀ c₁ c₂ with
  | _ m ih =>
    rw [rank_eq, rank_eq S', hnode, hlen]
    simp only [ht]
    refine max_le_max (max_le_max (max_le_max (hs _ _ _) ?_) ?_) ?_
    · split_ifs with h0
      · exact le_rfl
      · exact Nat.add_le_add_right (ih (c₀ - 1 + c₁ + c₂) (by omega) (c₀ - 1) c₁ c₂ rfl) _
    · split_ifs with h1
      · exact le_rfl
      · exact Nat.add_le_add_right (ih (c₀ + (c₁ - 1) + c₂) (by omega) c₀ (c₁ - 1) c₂ rfl) _
    · split_ifs with h2
      · exact le_rfl
      · exact Nat.add_le_add_right (ih (c₀ + c₁ + (c₂ - 1)) (by omega) c₀ c₁ (c₂ - 1) rfl) _

end StripSystem

end OpenTanuki.Additivity.ExplicitPair.ProfileCheck
