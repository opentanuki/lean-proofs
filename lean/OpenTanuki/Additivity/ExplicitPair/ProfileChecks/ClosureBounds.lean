import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.Strips

/-!
# Profile checks: the recurrences stay below their targets

The strip comparisons give lower bounds `S.value` computed by the strip recurrence. To use them, an
argument shows that a true quantity dominates the recurrence. This module reduces that to the local
inequalities of the recurrence.

* `closeTable_le_of_closed`: let `u` be a table with `t ≤ u` on the table that satisfies both closure
  inequalities, `u(i - 1, j) + ⌈(u(k, j) - u(i - 1, j)) / (k - i + 1)⌉ ≤ u(i, j)` for
  `0 < i ≤ k < r` and its transpose. Then the closure of `t` stays below `u`. A table of true ranks
  that is nondecreasing and concave in each index satisfies both inequalities.
* `StripSystem.rank_le_of`: let `U` be a function of the states with `seed ≤ U` at every state and
  `U(c - e_i) + len_i · table_i ≤ U(c)` for each step, both within the range of node indices. Then
  the rank bound stays below `U` there, and so does the value of the system
  (`StripSystem.value_le_of`).
-/

namespace OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-- A sweep of a column `x` stays below a column `y` with `x ≤ y` that satisfies the closure
inequality `y(i) + ⌈(y(k) - y(i)) / (k - i)⌉ ≤ y(i + 1)` for `i + 1 ≤ k < len`. -/
theorem sweepColumn_le_of_closed {len : ℕ} {x y : ℕ → ℕ} (hxy : ∀ k < len, x k ≤ y k)
    (hy : ∀ i k, i + 1 ≤ k → k < len → y i + ceilDiv (y k - y i) (k - i) ≤ y (i + 1)) :
    ∀ i < len, sweepColumn len x i ≤ y i := by
  intro i
  induction i with
  | zero => intro hi; exact hxy 0 hi
  | succ i ih =>
    intro hi
    have hs := ih (by omega)
    have hmono : y i ≤ y (i + 1) := by
      have := hy i (i + 1) le_rfl hi
      rw [show i + 1 - i = 1 by omega, ceilDiv_one] at this
      omega
    rw [sweepColumn_succ]
    have : maxList ((List.range' (i + 1) (len - (i + 1))).map fun k =>
        ceilDiv (x k - sweepColumn len x i) (k - i)) ≤ y (i + 1) - sweepColumn len x i := by
      refine maxList_le fun v hv => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv
      rw [List.mem_range'_1] at hk
      have h1 := add_ceilDiv_sub_mono hs (hxy k (by omega)) (b := k - i) (by omega)
      have h2 := hy i k (by omega) (by omega)
      omega
    omega

/-- The closure of `t` stays below every table `u` with `t ≤ u` on the table that satisfies both
closure inequalities. -/
theorem closeTable_le_of_closed {r c : ℕ} {t u : ℕ → ℕ → ℕ} (htu : ∀ i < r, ∀ j < c, t i j ≤ u i j)
    (hrow : ∀ i j k, 0 < i → i ≤ k → k < r → j < c →
      u (i - 1) j + ceilDiv (u k j - u (i - 1) j) (k - i + 1) ≤ u i j)
    (hcol : ∀ i j k, 0 < j → j ≤ k → k < c → i < r →
      u i (j - 1) + ceilDiv (u i k - u i (j - 1)) (k - j + 1) ≤ u i j) :
    ∀ i < r, ∀ j < c, closeTable r c t i j ≤ u i j := by
  have hround : ∀ t' : ℕ → ℕ → ℕ, (∀ i < r, ∀ j < c, t' i j ≤ u i j) →
      ∀ i < r, ∀ j < c, closeRound r c t' i j ≤ u i j := by
    intro t' ht' i hi j hj
    have hrows : ∀ i < r, ∀ j < c, sweepRows r t' i j ≤ u i j := by
      intro i hi j hj
      refine sweepColumn_le_of_closed (x := fun k => t' k j) (y := fun k => u k j)
        (fun k hk => ht' k hk j hj) (fun i' k h1 h2 => ?_) i hi
      have := hrow (i' + 1) j k (by omega) h1 h2 hj
      rwa [show i' + 1 - 1 = i' by omega, show k - (i' + 1) + 1 = k - i' by omega] at this
    refine sweepColumn_le_of_closed (x := fun k => sweepRows r t' i k) (y := fun k => u i k)
      (fun k hk => hrows i hi k hk) (fun j' k h1 h2 => ?_) j hj
    have := hcol i (j' + 1) k (by omega) h1 h2 hi
    rwa [show j' + 1 - 1 = j' by omega, show k - (j' + 1) + 1 = k - j' by omega] at this
  have hiter : ∀ (fuel : ℕ) (t' : ℕ → ℕ → ℕ), (∀ i < r, ∀ j < c, t' i j ≤ u i j) →
      ∀ i < r, ∀ j < c, closeIter r c fuel t' i j ≤ u i j := by
    intro fuel
    induction fuel with
    | zero => intro t' ht'; exact ht'
    | succ fuel ih =>
      intro t' ht'
      have hm : ∀ i < r, ∀ j < c, materialize r c (closeRound r c t') i j ≤ u i j :=
        fun i hi j hj => by rw [materialize_apply _ hi hj]; exact hround t' ht' i hi j hj
      simp only [closeIter]
      split_ifs
      · exact hm
      · exact ih _ hm
  exact hiter _ t htu

namespace StripSystem

variable (S : StripSystem)

/-- The rank bound stays below every function `U` of the states that dominates the seeds and
satisfies `U(c - e_i) + len_i · table_i ≤ U(c)` for every step in every mode `i`, at the states
`c` with `c_i < size i` for every mode. -/
theorem rank_le_of (U : ℕ → ℕ → ℕ → ℕ)
    (hseed : ∀ c₀ c₁ c₂, c₀ < S.size 0 → c₁ < S.size 1 → c₂ < S.size 2 →
      S.seed (S.node 0 c₀) (S.node 1 c₁) (S.node 2 c₂) ≤ U c₀ c₁ c₂)
    (h₀ : ∀ c₀ c₁ c₂, c₀ + 1 < S.size 0 → c₁ < S.size 1 → c₂ < S.size 2 →
      U c₀ c₁ c₂ + S.len 0 (c₀ + 1) * S.table 0 c₁ c₂ ≤ U (c₀ + 1) c₁ c₂)
    (h₁ : ∀ c₀ c₁ c₂, c₀ < S.size 0 → c₁ + 1 < S.size 1 → c₂ < S.size 2 →
      U c₀ c₁ c₂ + S.len 1 (c₁ + 1) * S.table 1 c₀ c₂ ≤ U c₀ (c₁ + 1) c₂)
    (h₂ : ∀ c₀ c₁ c₂, c₀ < S.size 0 → c₁ < S.size 1 → c₂ + 1 < S.size 2 →
      U c₀ c₁ c₂ + S.len 2 (c₂ + 1) * S.table 2 c₀ c₁ ≤ U c₀ c₁ (c₂ + 1)) :
    ∀ c₀ c₁ c₂, c₀ < S.size 0 → c₁ < S.size 1 → c₂ < S.size 2 →
      S.rank c₀ c₁ c₂ ≤ U c₀ c₁ c₂ := by
  intro c₀ c₁ c₂
  induction h : c₀ + c₁ + c₂ using Nat.strong_induction_on generalizing c₀ c₁ c₂ with
  | _ m ih =>
    intro hc₀ hc₁ hc₂
    rw [rank_eq]
    refine max_le (max_le (max_le (hseed _ _ _ hc₀ hc₁ hc₂) ?_) ?_) ?_
    · split_ifs with h0
      · exact Nat.zero_le _
      · obtain ⟨d, rfl⟩ : ∃ d, c₀ = d + 1 := ⟨c₀ - 1, by omega⟩
        exact le_trans (Nat.add_le_add_right
          (ih (d + c₁ + c₂) (by omega) d c₁ c₂ rfl (by omega) hc₁ hc₂) _) (h₀ d c₁ c₂ hc₀ hc₁ hc₂)
    · split_ifs with h1
      · exact Nat.zero_le _
      · obtain ⟨d, rfl⟩ : ∃ d, c₁ = d + 1 := ⟨c₁ - 1, by omega⟩
        exact le_trans (Nat.add_le_add_right
          (ih (c₀ + d + c₂) (by omega) c₀ d c₂ rfl hc₀ (by omega) hc₂) _) (h₁ c₀ d c₂ hc₀ hc₁ hc₂)
    · split_ifs with h2
      · exact Nat.zero_le _
      · obtain ⟨d, rfl⟩ : ∃ d, c₂ = d + 1 := ⟨c₂ - 1, by omega⟩
        exact le_trans (Nat.add_le_add_right
          (ih (c₀ + c₁ + d) (by omega) c₀ c₁ d rfl hc₀ hc₁ (by omega)) _) (h₂ c₀ c₁ d hc₀ hc₁ hc₂)

/-- The value of the system stays below every function `U` as in `rank_le_of`, at the last state,
when every mode has at least one node. -/
theorem value_le_of (U : ℕ → ℕ → ℕ → ℕ) (hn₀ : 0 < S.size 0) (hn₁ : 0 < S.size 1)
    (hn₂ : 0 < S.size 2)
    (hseed : ∀ c₀ c₁ c₂, c₀ < S.size 0 → c₁ < S.size 1 → c₂ < S.size 2 →
      S.seed (S.node 0 c₀) (S.node 1 c₁) (S.node 2 c₂) ≤ U c₀ c₁ c₂)
    (h₀ : ∀ c₀ c₁ c₂, c₀ + 1 < S.size 0 → c₁ < S.size 1 → c₂ < S.size 2 →
      U c₀ c₁ c₂ + S.len 0 (c₀ + 1) * S.table 0 c₁ c₂ ≤ U (c₀ + 1) c₁ c₂)
    (h₁ : ∀ c₀ c₁ c₂, c₀ < S.size 0 → c₁ + 1 < S.size 1 → c₂ < S.size 2 →
      U c₀ c₁ c₂ + S.len 1 (c₁ + 1) * S.table 1 c₀ c₂ ≤ U c₀ (c₁ + 1) c₂)
    (h₂ : ∀ c₀ c₁ c₂, c₀ < S.size 0 → c₁ < S.size 1 → c₂ + 1 < S.size 2 →
      U c₀ c₁ c₂ + S.len 2 (c₂ + 1) * S.table 2 c₀ c₁ ≤ U c₀ c₁ (c₂ + 1)) :
    S.value ≤ U (S.size 0 - 1) (S.size 1 - 1) (S.size 2 - 1) :=
  S.rank_le_of U hseed h₀ h₁ h₂ _ _ _ (by omega) (by omega) (by omega)

end StripSystem

end OpenTanuki.Additivity.ExplicitPair.ProfileCheck
