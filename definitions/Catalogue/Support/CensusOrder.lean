import Mathlib.Data.List.Nodup

/-! Distinct values of a function on a list from an increasing order, for the census modules: a check
`ascendingOn f b l` that the values of `f` exceed `b` and increase strictly along `l`, lemmas that
split it along an append, so that a census can be checked in chunks, and the statement that the
values are then pairwise distinct (`nodup_map_of_ascendingOn`). -/

namespace Catalogue.Census

variable {α : Type*} (f : α → ℕ)

/-- The values of `f` on a list exceed `b` and increase strictly along the list. -/
def ascendingOn : ℕ → List α → Bool
  | _, [] => true
  | b, r :: rs => decide (b < f r) && ascendingOn (f r) rs

/-- The value of `f` on the last element of a list, or `b` for the empty list. -/
def lastOn : ℕ → List α → ℕ
  | b, [] => b
  | _, r :: rs => lastOn (f r) rs

/-- `ascendingOn` splits along an append at the last value of the first part. -/
theorem ascendingOn_append (b : ℕ) (l₁ l₂ : List α) :
    ascendingOn f b (l₁ ++ l₂) = (ascendingOn f b l₁ && ascendingOn f (lastOn f b l₁) l₂) := by
  induction l₁ generalizing b with
  | nil => simp only [List.nil_append, ascendingOn, lastOn, Bool.true_and]
  | cons r rs ih => simp only [List.cons_append, ascendingOn, lastOn, ih, Bool.and_assoc]

/-- The last value of an append is the last value of the second part, started from the first. -/
theorem lastOn_append (b : ℕ) (l₁ l₂ : List α) :
    lastOn f b (l₁ ++ l₂) = lastOn f (lastOn f b l₁) l₂ := by
  induction l₁ generalizing b with
  | nil => rfl
  | cons r rs ih => exact ih (f r)

variable {f}

/-- Every element of an ascending list has a value above the bound. -/
theorem lt_of_ascendingOn : ∀ {b : ℕ} {l : List α}, ascendingOn f b l = true → ∀ r ∈ l, b < f r
  | _, [], _, r, hr => absurd hr List.not_mem_nil
  | _, s :: rs, h, r, hr => by
    rw [ascendingOn, Bool.and_eq_true_iff, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.1
    · exact Nat.lt_trans h.1 (lt_of_ascendingOn h.2 r hr)

/-- The values of `f` on an ascending list are pairwise distinct. -/
theorem nodup_map_of_ascendingOn : ∀ {b : ℕ} {l : List α}, ascendingOn f b l = true →
    (l.map f).Nodup
  | _, [], _ => List.nodup_nil
  | _, s :: rs, h => by
    rw [ascendingOn, Bool.and_eq_true_iff, decide_eq_true_eq] at h
    refine List.nodup_cons.mpr ⟨fun hs => ?_, nodup_map_of_ascendingOn h.2⟩
    obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs
    exact Nat.lt_irrefl _ (hrs ▸ lt_of_ascendingOn h.2 r hr)

/-- The numbers of a list exceed `b` and increase strictly along the list. -/
def ascendingNat : ℕ → List ℕ → Bool
  | _, [] => true
  | b, v :: vs => decide (b < v) && ascendingNat v vs

/-- The last number of a list, or `b` for the empty list. -/
def lastNat : ℕ → List ℕ → ℕ
  | b, [] => b
  | _, v :: vs => lastNat v vs

/-- `ascendingOn` reads only the values of `f`. -/
theorem ascendingOn_eq_map (f : α → ℕ) (b : ℕ) (l : List α) :
    ascendingOn f b l = ascendingNat b (l.map f) := by
  induction l generalizing b with
  | nil => rfl
  | cons r rs ih => simp only [ascendingOn, ascendingNat, List.map_cons, ih]

/-- `lastOn` reads only the values of `f`. -/
theorem lastOn_eq_map (f : α → ℕ) (b : ℕ) (l : List α) : lastOn f b l = lastNat b (l.map f) := by
  induction l generalizing b with
  | nil => rfl
  | cons r rs ih => simp only [lastOn, lastNat, List.map_cons, ih]

end Catalogue.Census
