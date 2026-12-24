import Catalogue.FreeSemigroups
import Catalogue.Properties.FreeMonoids

/-! The properties of the free semigroups `X_k^+` that the record O000635 asserts.

* `X_k^+` is associative (`isAssociative`), being Mathlib's semigroup `FreeSemigroup (Fin k)`.
* `X_k^+` is not unital (`not_isUnital`): concatenation adds lengths, which are at least one.
* `X_k^+` is commutative for `k ≤ 1` (`isCommutative`) and not commutative for `k ≥ 2`
  (`not_isCommutative`): `x_1x_2 ≠ x_2x_1`.
* `X_k^+` is infinite for `k ≥ 1` (`not_finite`). -/

namespace Catalogue.FreeSemigroups

open Properties

/-- The free semigroup `X_k^+` is associative: concatenation of words is associative. -/
theorem isAssociative (k : ℕ) : IsAssociative (FreeSemigroups k) :=
  isAssociative_iff.2 mul_assoc

/-- The free semigroup `X_k^+` is not unital: the length of `uu` is twice the length of `u`,
which is at least one, so no word `u` satisfies `uu = u`. -/
theorem not_isUnital (k : ℕ) : ¬ Properties.IsUnital (FreeSemigroups k) :=
  not_isUnital_of fun u => ⟨u, Or.inl fun h => by
    have := congrArg FreeSemigroup.length h
    rw [FreeSemigroup.length_mul] at this
    have : 0 < u.length := Nat.succ_pos _
    omega⟩

/-- For `k ≤ 1`, which includes the record's `k = 1`, the free semigroup `X_k^+` is commutative:
two nonempty words in one letter are determined by their lengths. -/
theorem isCommutative {k : ℕ} (hk : k ≤ 1) : IsCommutative (FreeSemigroups k) := by
  have : Subsingleton (Fin k) := Fin.subsingleton_iff_le_one.2 hk
  refine isCommutative_iff.2 fun ⟨a, l₁⟩ ⟨b, l₂⟩ => ?_
  rw [FreeSemigroup.mk_mul_mk, FreeSemigroup.mk_mul_mk, Subsingleton.elim a b]
  congr 1
  exact FreeMonoids.list_eq_of_length_eq (by simp only [List.length_append, List.length_cons]; omega)

/-- For `k ≥ 2` the free semigroup `X_k^+` is not commutative: the words `x_1x_2` and `x_2x_1`
have different first letters. -/
theorem not_isCommutative {k : ℕ} (hk : 2 ≤ k) : ¬ IsCommutative (FreeSemigroups k) := by
  refine not_isCommutative_of (x := FreeSemigroup.of ⟨0, by omega⟩)
    (y := FreeSemigroup.of ⟨1, by omega⟩) fun h => ?_
  have := congrArg FreeSemigroup.head h
  simp [FreeSemigroup.of] at this

/-- For `k ≥ 1` the free semigroup `X_k^+` is infinite: the powers `x_1^{n+1}` have the lengths
`1, 2, 3, …`. -/
theorem not_finite {k : ℕ} (hk : 0 < k) : ¬ Finite (FreeSemigroups k) := by
  rw [not_finite_iff_infinite]
  refine Infinite.of_injective (fun n => (⟨⟨0, hk⟩, List.replicate n ⟨0, hk⟩⟩ : FreeSemigroups k))
    fun m n h => ?_
  simpa using congrArg (fun w : FreeSemigroups k => w.tail.length) h

end Catalogue.FreeSemigroups
