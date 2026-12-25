import OpenTanuki.Additivity.ExplicitPair.StripBounds.CombinedRecurrence
import OpenTanuki.Additivity.ExplicitPair.StripBounds.AugmentedImage

/-!
# Strip bounds: the recurrence of restored images with full pair bounds

Fix a profile `p` with coranks `f_i = n_i - p_i`. The pair bound `imagePair` of
`ProfileChecks/Recurrences.lean` is the largest of the ordinary bound, the two-block bound
`pairedImageTerm`, the joint bound `augmented` with a partial cut and, when all image directions
are restored, the joint bound `augmented` at full widths. This module shows that it stays below the
gains of the recurrence of restored images (`PairBoundBelowGains`,
`StripBounds/CombinedRecurrence.lean`), and so does the full pair bound `fullImagePair` of
`StripBounds/CombinedImageCheck.lean`.

* The pair bounds `augmentedImagePair` of `StripBounds/AugmentedImage.lean`, the largest of the
  split bound and of the two joint bounds, stay below the gains by `augmentedImagePair_le_gain`
  (`augmentedImagePair_belowGains`).
* Every entry of `imagePair` is at most the combined pair bound or the pair bound
  `augmentedImagePair` (`imagePair_le_max`). Hence `imagePair` stays below the gains
  (`imagePair_belowGains`), and so does the larger of the combined pair bound and `imagePair`
  (`fullImagePair_belowGains`).

With `threshold_lt_rank_frozenFull_of_checkSeededImage`, an accepted certificate of
`checkSeededImage fullImagePair` therefore proves that the frozen derivative of the generic
modified core, for maps of the profile of the certificate, has rank greater than
`26 (37 - 2) + D(p)`.
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-- The pair bounds `augmentedImagePair` stay below the gains. -/
theorem augmentedImagePair_belowGains : PairBoundBelowGains augmentedImagePair :=
  fun s L Φ Γ hΦrank hΦL hΦ0 hΓ j k hjk a b ha hb =>
    augmentedImagePair_le_gain s L Φ Γ hΦrank hΦL hΦ0 hΓ j k hjk a b ha hb

/-- The pair bound `imagePair` of the profile checks is at most the larger of the combined pair
bound and the pair bound `augmentedImagePair`: its ordinary bound is part of the split bound, its
two-block bound is part of the combined pair bound, and its joint bounds are those of
`augmentedImagePair`. -/
theorem imagePair_le_max (p : Profile) (i j a b : ℕ) :
    imagePair p i j a b ≤ max (combinedPair p i j a b) (augmentedImagePair p i j a b) := by
  have h₁ : ordinaryImagePair p i j a b ≤
      max (combinedPair p i j a b) (augmentedImagePair p i j a b) :=
    le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have h₂ : pairedImageTerm p i j a b ≤
      max (combinedPair p i j a b) (augmentedImagePair p i j a b) :=
    le_max_of_le_left (le_max_right _ _)
  have h₃ : augmented (width i) (width j) (width i) (width j) (p.get i) (p.get j) a b
      (ordinaryImagePair p i j a b) false ≤
      max (combinedPair p i j a b) (augmentedImagePair p i j a b) :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have h₄ : a = p.get i ∧ b = p.get j → augmented (width i) (width j) (width i) (width j) a b a b
      (min q (width i * width j)) true ≤
      max (combinedPair p i j a b) (augmentedImagePair p i j a b) := fun h =>
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_of_eq (ite_eq_left_of_eq_true _ _ (eq_true h)).symm)))
  unfold imagePair
  refine maxList_le fun x hx => ?_
  split_ifs at hx with hab
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl) | rfl
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄ hab
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃

/-- The pair bound `imagePair` of the profile checks stays below the gains. -/
theorem imagePair_belowGains : PairBoundBelowGains imagePair :=
  (combinedPair_belowGains.max augmentedImagePair_belowGains).of_le imagePair_le_max

/-- The full pair bound stays below the gains. -/
theorem fullImagePair_belowGains : PairBoundBelowGains fullImagePair :=
  combinedPair_belowGains.max imagePair_belowGains

end OpenTanuki.Additivity.ExplicitPair.StripBound
