import Catalogue.FreeRacks
import Catalogue.Properties.Support.MagmasSemigroupsQuandles
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Group

/-! The properties of the free racks `FR_k` that the record O000652 asserts, for `k ≥ 1`, and the
rack axioms of its construction.

* `FR_k` satisfies the rack axioms (`isRack`): the right multiplication by `(b, v)` has the
  inverse `(a, w) ↦ (a, w v⁻¹ b⁻¹ v)`, and `(x ▷ y) ▷ z = (x ▷ z) ▷ (y ▷ z)`.
* `FR_k` is not idempotent (`not_isIdempotent`): `(x_1, 1) ▷ (x_1, 1) = (x_1, x_1)`.
* `FR_k` is infinite (`not_finite`): the elements `(x_1, x_1^m)` are distinct.
* `FR_k` is neither associative nor commutative (`not_isAssociative`, `not_isCommutative`),
  which the algebra `R[FR_k]` inherits, and its right multiplications are injective
  (`mul_right_injective`). -/

namespace Catalogue.FreeRacks

open Properties FreeGroup

variable {k : ℕ}

/-- The free rack `FR_k` satisfies the rack axioms: every right multiplication is a bijection,
and `(x ▷ y) ▷ z = (x ▷ z) ▷ (y ▷ z)`. -/
theorem isRack (k : ℕ) : IsRack (FreeRacks k) := by
  refine ⟨fun y => ?_, fun x y z => ?_⟩
  · refine Function.bijective_iff_has_inverse.2
      ⟨fun x => ⟨x.a, x.w * y.w⁻¹ * (of y.a)⁻¹ * y.w⟩, fun x => ?_, fun x => ?_⟩ <;>
    · ext
      · rfl
      · simp only [mul_def]
        group
  · ext
    · rfl
    · simp only [mul_def]
      group

/-- For `k ≥ 1` the free rack `FR_k` is not idempotent:
`(x_1, 1) ▷ (x_1, 1) = (x_1, x_1) ≠ (x_1, 1)`. -/
theorem not_isIdempotent (hk : 0 < k) : ¬ IsIdempotent (FreeRacks k) := fun h => by
  have := congrArg FreeRacks.w (h ⟨⟨0, hk⟩, 1⟩)
  simp only [mul_def, inv_one, mul_one, one_mul] at this
  exact of_ne_one _ this

/-- For `k ≥ 1` the free rack `FR_k` is infinite: the elements `(x_1, x_1^m)` are distinct, since
the homomorphism to `ℤ` that sends every generator to `1` sends `x_1^m` to `m`. -/
theorem not_finite (hk : 0 < k) : ¬ Finite (FreeRacks k) := by
  rw [not_finite_iff_infinite]
  refine Infinite.of_injective (fun m : ℕ => (⟨⟨0, hk⟩, of ⟨0, hk⟩ ^ m⟩ : FreeRacks k))
    fun m n h => ?_
  have := congrArg (fun x : FreeRacks k =>
    Multiplicative.toAdd (FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ)) x.w)) h
  simpa using this

/-- For `k ≥ 1` the free rack `FR_k` is not associative: with `x = (x_1, 1)`,
`(x ▷ x) ▷ x = (x_1, x_1²)` and `x ▷ (x ▷ x) = (x_1, x_1)`. -/
theorem not_isAssociative (hk : 0 < k) : ¬ IsAssociative (FreeRacks k) := by
  refine not_isAssociative_of (x := ⟨⟨0, hk⟩, 1⟩) (y := ⟨⟨0, hk⟩, 1⟩) (z := ⟨⟨0, hk⟩, 1⟩)
    fun h => ?_
  have := congrArg FreeRacks.w h
  simp only [mul_def, inv_one, mul_one, one_mul, inv_mul_cancel] at this
  exact of_ne_one _ (mul_eq_right.1 this)

/-- For `k ≥ 1` the free rack `FR_k` is not commutative:
`(x_1, 1) ▷ (x_1, x_1) = (x_1, x_1)` and `(x_1, x_1) ▷ (x_1, 1) = (x_1, x_1²)`. -/
theorem not_isCommutative (hk : 0 < k) : ¬ IsCommutative (FreeRacks k) := by
  refine not_isCommutative_of (x := ⟨⟨0, hk⟩, 1⟩) (y := ⟨⟨0, hk⟩, of ⟨0, hk⟩⟩) fun h => ?_
  have := congrArg FreeRacks.w h
  simp only [mul_def, inv_one, mul_one, one_mul, inv_mul_cancel] at this
  exact of_ne_one _ (mul_eq_right.1 this.symm)

/-- Right multiplication in `FR_k` is injective: `(a, w) ▷ y = (a', w') ▷ y` forces `a = a'` and
`w = w'`. -/
theorem mul_right_injective (y : FreeRacks k) : Function.Injective fun x : FreeRacks k => x * y :=
  fun x x' h => by
    have ha := congrArg FreeRacks.a h
    have hw := congrArg FreeRacks.w h
    simp only [mul_def] at ha hw
    exact FreeRacks.ext ha (mul_right_cancel (mul_right_cancel (mul_right_cancel hw)))

end Catalogue.FreeRacks
