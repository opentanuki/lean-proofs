import Catalogue.PlacticMonoids
import Catalogue.Properties.FreeMonoids

/-! The properties of the plactic monoids `Pl_k` that the record O000637 asserts.

* `Pl_k` is associative and unital (`isAssociative`, `isUnital`), being a quotient of a free
  monoid by a congruence, with the class of the empty word as identity.
* `Pl_k` is commutative for `k ≤ 1` (`isCommutative`), as a quotient of a commutative monoid.
* `Pl_k` is not commutative for `k ≥ 2` (`not_isCommutative`) and is infinite for `k ≥ 1`
  (`not_finite`). Both use the congruence `shortCon` that relates two words when they are equal
  or have the same length of at least three: every Knuth relation relates two words of length
  three, so the Knuth congruence lies below `shortCon`, which keeps the words `12` and `21` apart
  and preserves length. -/

namespace Catalogue.PlacticMonoids

open Properties

/-- The plactic monoid `Pl_k` is associative. -/
theorem isAssociative (k : ℕ) : IsAssociative (PlacticMonoids k) :=
  isAssociative_iff.2 mul_assoc

/-- The plactic monoid `Pl_k` is unital: the class of the empty word is the identity. -/
theorem isUnital (k : ℕ) : Properties.IsUnital (PlacticMonoids k) :=
  isUnital_of_one 1 fun x => ⟨one_mul x, mul_one x⟩

/-- For `k ≤ 1`, which includes the record's `k = 1`, the plactic monoid `Pl_k` is commutative:
it is a quotient of the free monoid on at most one letter, which is commutative. -/
theorem isCommutative {k : ℕ} (hk : k ≤ 1) : IsCommutative (PlacticMonoids k) := by
  refine isCommutative_iff.2 fun x y => ?_
  induction x using Con.induction_on with | H a =>
  induction y using Con.induction_on with | H b =>
  rw [← Con.coe_mul, ← Con.coe_mul, isCommutative_iff.1 (FreeMonoids.isCommutative hk) a b]

/-- The congruence on words that relates `u` and `v` when `u = v`, or when `u` and `v` have the
same length and this length is at least three. -/
def shortCon (k : ℕ) : Con (FreeMonoid (Fin k)) where
  r u v := u = v ∨ (3 ≤ (FreeMonoid.toList u).length ∧
    (FreeMonoid.toList u).length = (FreeMonoid.toList v).length)
  iseqv := ⟨fun _ => Or.inl rfl,
    fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr ⟨h.2 ▸ h.1, h.2.symm⟩,
    fun h₁ h₂ => by
      rcases h₁ with rfl | h₁
      · exact h₂
      · rcases h₂ with rfl | h₂
        · exact Or.inr h₁
        · exact Or.inr ⟨h₁.1, h₁.2.trans h₂.2⟩⟩
  mul' := fun {w x y z} h₁ h₂ => by
    rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
    · exact Or.inl rfl
    all_goals
      right
      simp only [FreeMonoid.toList_mul, List.length_append]
      omega

/-- The Knuth congruence lies below `shortCon`: each Knuth relation relates two words of length
three. -/
theorem conGen_le_shortCon (k : ℕ) : conGen (Knuth k) ≤ shortCon k := by
  rw [Con.conGen_le]
  intro u v h
  cases h <;> exact Or.inr ⟨by simp, by simp⟩

/-- Knuth-equivalent words have the same length. -/
theorem length_eq_of_mk_eq {k : ℕ} {u v : FreeMonoid (Fin k)} (h : mk u = mk v) :
    (FreeMonoid.toList u).length = (FreeMonoid.toList v).length := by
  rcases conGen_le_shortCon k ((Con.eq _).1 h) with rfl | h
  · rfl
  · exact h.2

/-- For `k ≥ 2` the plactic monoid `Pl_k` is not commutative: the words `12` and `21` (here
`01` and `10`) have length two, so no Knuth relation applies to them, and they stay different. -/
theorem not_isCommutative {k : ℕ} (hk : 2 ≤ k) : ¬ IsCommutative (PlacticMonoids k) := by
  refine not_isCommutative_of (x := mk (FreeMonoid.of ⟨0, by omega⟩))
    (y := mk (FreeMonoid.of ⟨1, by omega⟩)) fun h => ?_
  rw [← Con.coe_mul, ← Con.coe_mul] at h
  rcases conGen_le_shortCon k ((Con.eq _).1 h) with h | h
  · have := congrArg (fun w : FreeMonoid (Fin k) => (FreeMonoid.toList w).head?) h
    simp at this
  · simp at h

/-- For `k ≥ 1` the plactic monoid `Pl_k` is infinite: the Knuth relations preserve length, and
the classes of the powers of the letter `1` have every length. -/
theorem not_finite {k : ℕ} (hk : 0 < k) : ¬ Finite (PlacticMonoids k) := by
  rw [not_finite_iff_infinite]
  refine Infinite.of_injective (fun n => mk (FreeMonoid.ofList (List.replicate n (⟨0, hk⟩ : Fin k))))
    fun m n h => ?_
  simpa using length_eq_of_mk_eq h

end Catalogue.PlacticMonoids
