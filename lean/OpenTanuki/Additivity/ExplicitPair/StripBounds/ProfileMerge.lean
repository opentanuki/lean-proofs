import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.Basic

/-!
# Profile checks: merges of lists of profiles

A list `s` is a merge of the lists `l₁` and `l₂` if it interleaves them, keeping the order within
each. The check `mergeCheck s l₁ l₂` walks through `s` and removes each element from the head of
`l₁` or, failing that, of `l₂`. It runs in time linear in the length of `s`. An accepted check
proves that `s` is a permutation of `l₁ ++ l₂` (`perm_of_mergeCheck`), so every element of `s` lies
in `l₁` or in `l₂`, and every element of `l₁` and of `l₂` lies in `s`.
-/

namespace OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-- Checks that `s` is a merge of `l₁` and `l₂`: each element of `s` in turn is the head of `l₁`
or of `l₂`, and is removed from there. -/
def mergeCheck : List Profile → List Profile → List Profile → Bool
  | [], l₁, l₂ => l₁.isEmpty && l₂.isEmpty
  | p :: s, l₁, l₂ =>
    if l₁.head? = some p then mergeCheck s l₁.tail l₂
    else if l₂.head? = some p then mergeCheck s l₁ l₂.tail
    else false

/-- An accepted merge check proves that `s` is a permutation of `l₁ ++ l₂`. -/
theorem perm_of_mergeCheck : ∀ {s l₁ l₂ : List Profile}, mergeCheck s l₁ l₂ = true →
    s.Perm (l₁ ++ l₂)
  | [], l₁, l₂, h => by
    simp only [mergeCheck, Bool.and_eq_true, List.isEmpty_iff] at h
    rw [h.1, h.2]
    exact List.Perm.refl _
  | p :: s, l₁, l₂, h => by
    unfold mergeCheck at h
    split_ifs at h with h₁ h₂
    · obtain ⟨t, rfl⟩ : ∃ t, l₁ = p :: t := by
        cases l₁ with
        | nil => simp at h₁
        | cons a t => simp only [List.head?_cons, Option.some.injEq] at h₁; exact ⟨t, h₁ ▸ rfl⟩
      exact (perm_of_mergeCheck h).cons p
    · obtain ⟨t, rfl⟩ : ∃ t, l₂ = p :: t := by
        cases l₂ with
        | nil => simp at h₂
        | cons a t => simp only [List.head?_cons, Option.some.injEq] at h₂; exact ⟨t, h₂ ▸ rfl⟩
      exact ((perm_of_mergeCheck h).cons p).trans List.perm_middle.symm

end OpenTanuki.Additivity.ExplicitPair.ProfileCheck
