import Catalogue.FreeMonoids
import Catalogue.Properties.Support.MagmasSemigroupsQuandles

/-! The properties of the free monoids `X_k^*` that the record O000633 asserts.

* `X_k^*` is associative and unital, with the empty word as identity (`isAssociative`,
  `isUnital`), being Mathlib's monoid `FreeMonoid (Fin k)`.
* `X_k^*` is commutative for `k ≤ 1`, the record's `k = 1` (`isCommutative`): two words in one
  letter are determined by their lengths. It is not commutative for `k ≥ 2`
  (`not_isCommutative`): `x_1x_2 ≠ x_2x_1`.
* `X_k^*` is infinite for `k ≥ 1` (`not_finite`): the powers of `x_1` have every length. -/

namespace Catalogue.FreeMonoids

open Properties

/-- The free monoid `X_k^*` is associative: concatenation of words is associative. -/
theorem isAssociative (k : ℕ) : IsAssociative (FreeMonoids k) :=
  isAssociative_iff.2 mul_assoc

/-- The free monoid `X_k^*` is unital: the empty word is the identity. -/
theorem isUnital (k : ℕ) : Properties.IsUnital (FreeMonoids k) :=
  isUnital_of_one 1 fun x => ⟨one_mul x, mul_one x⟩

/-- Two lists over a type with at most one element are equal when their lengths are. -/
theorem list_eq_of_length_eq {α : Type*} [Subsingleton α] {l₁ l₂ : List α}
    (h : l₁.length = l₂.length) : l₁ = l₂ :=
  List.ext_getElem h fun _ _ _ => Subsingleton.elim _ _

/-- For `k ≤ 1`, which includes the record's `k = 1`, the free monoid `X_k^*` is commutative:
`x_1^a x_1^b = x_1^{a+b} = x_1^b x_1^a`. -/
theorem isCommutative {k : ℕ} (hk : k ≤ 1) : IsCommutative (FreeMonoids k) := by
  have : Subsingleton (Fin k) := Fin.subsingleton_iff_le_one.2 hk
  refine isCommutative_iff.2 fun x y => FreeMonoid.toList.injective ?_
  simp only [FreeMonoid.toList_mul]
  exact list_eq_of_length_eq (by simp [Nat.add_comm])

/-- For `k ≥ 2` the free monoid `X_k^*` is not commutative: the words `x_1x_2` and `x_2x_1` have
different first letters. -/
theorem not_isCommutative {k : ℕ} (hk : 2 ≤ k) : ¬ IsCommutative (FreeMonoids k) := by
  refine not_isCommutative_of (x := FreeMonoid.of ⟨0, by omega⟩) (y := FreeMonoid.of ⟨1, by omega⟩)
    fun h => ?_
  have := congrArg (fun w : FreeMonoids k => (FreeMonoid.toList w).head?) h
  simp at this

/-- For `k ≥ 1` the free monoid `X_k^*` is infinite: the powers `x_1^n` have the lengths
`0, 1, 2, …`. -/
theorem not_finite {k : ℕ} (hk : 0 < k) : ¬ Finite (FreeMonoids k) := by
  rw [not_finite_iff_infinite]
  refine Infinite.of_injective (fun n => FreeMonoid.ofList (List.replicate n (⟨0, hk⟩ : Fin k)))
    fun m n h => ?_
  simpa using congrArg (fun w : FreeMonoids k => (FreeMonoid.toList w).length) h

end Catalogue.FreeMonoids
