import Catalogue.FreeQuandles
import Catalogue.Properties.Support.MagmasSemigroupsQuandles
import Mathlib.Tactic.Group

/-! The properties of the free quandles `FQ_k` that the record O000654 asserts, and the quandle
axioms of its construction.

* `FQ_k` satisfies the quandle axioms (`isQuandle`): the right multiplication `u ↦ v⁻¹ u v` has
  the inverse `u ↦ v u v⁻¹`, `(u ▷ v) ▷ w = (u ▷ w) ▷ (v ▷ w)`, and `u ▷ u = u`; in particular it
  is idempotent (`isIdempotent`).
* `FQ_1` is finite (`finite_one`): the generator `x_1` commutes with every element of the free
  group on one generator, so its only conjugate is `x_1`; having one element, `FQ_1` is
  associative, commutative, and unital (`isAssociative_one`, `isCommutative_one`, `isUnital_one`).
* For `k ≥ 2`, `FQ_k` is infinite (`not_finite`): the conjugates `x_2^{-m} x_1 x_2^m` are distinct,
  since their permutations of `ℤ` under `FreeGroupWitness.rep` send `0` to `-2m`.
* For `k ≥ 2`, `FQ_k` is neither associative nor commutative (`not_isAssociative`,
  `not_isCommutative`), which the algebra `R[FQ_k]` inherits. -/

namespace Catalogue.FreeQuandles

open Properties FreeGroup FreeGroupWitness

variable {k : ℕ}

/-- Elements of `FQ_k` are equal when their underlying elements of the free group are. -/
theorem ext_val {u v : FreeQuandles k} (h : val u = val v) : u = v := Subtype.ext h

/-- The element `conj i w` of `FQ_k` is the conjugate `w⁻¹ x_i w`. -/
theorem val_conj (i : Fin k) (w : FreeGroup (Fin k)) : val (conj i w) = w⁻¹ * of i * w := rfl

/-- The free quandle `FQ_k` is idempotent: `u ▷ u = u⁻¹ u u = u`. -/
theorem isIdempotent (k : ℕ) : IsIdempotent (FreeQuandles k) := fun u =>
  ext_val (by rw [val_mul]; group)

/-- The free quandle `FQ_k` satisfies the quandle axioms: the right multiplication by `v` is a
bijection with inverse `u ↦ v u v⁻¹`, `(u ▷ v) ▷ w = (u ▷ w) ▷ (v ▷ w)`, and `u ▷ u = u`. -/
theorem isQuandle (k : ℕ) : IsQuandle (FreeQuandles k) := by
  refine ⟨⟨fun v => ?_, fun u v w => ext_val ?_⟩, isIdempotent k⟩
  · let g : FreeQuandles k → FreeQuandles k := fun u => ⟨v.1 * u.1 * v.1⁻¹, by
      obtain ⟨i, w, hw⟩ := u.2
      exact ⟨i, w * v.1⁻¹, by rw [hw, mul_inv_rev, inv_inv]; group⟩⟩
    refine Function.bijective_iff_has_inverse.2 ⟨g, fun u => ext_val ?_, fun u => ext_val ?_⟩
    · show val v * ((val v)⁻¹ * val u * val v) * (val v)⁻¹ = val u
      group
    · show (val v)⁻¹ * (val v * val u * (val v)⁻¹) * val v = val u
      group
  · simp only [val_mul]
    group

/-- The generator `x_1` of the free group on one generator commutes with every element. -/
theorem commute_of_fin_one (i : Fin 1) (w : FreeGroup (Fin 1)) : Commute (of i) w := by
  induction w using FreeGroup.induction_on with
  | one => exact Commute.one_right _
  | of j => rw [Subsingleton.elim i j]
  | inv_of j h => exact h.inv_right
  | mul a b ha hb => exact ha.mul_right hb

/-- The free quandle `FQ_1` on one generator has at most one element: every conjugate `w⁻¹ x_1 w`
equals `x_1`, since the free group on one generator is abelian. -/
theorem subsingleton_one : Subsingleton (FreeQuandles 1) := ⟨fun u v => by
  obtain ⟨i, w, hw⟩ := u.2
  obtain ⟨j, w', hw'⟩ := v.2
  apply ext_val
  rw [val, val, hw, hw', Subsingleton.elim i j, mul_assoc, (commute_of_fin_one j w).eq,
    inv_mul_cancel_left, mul_assoc, (commute_of_fin_one j w').eq, inv_mul_cancel_left]⟩

/-- The free quandle `FQ_1` on one generator is finite, since its only element is `x_1`. -/
theorem finite_one : Finite (FreeQuandles 1) :=
  have := subsingleton_one
  Finite.of_subsingleton

/-- The free quandle `FQ_1` on one generator is associative, having only one element. -/
theorem isAssociative_one : IsAssociative (FreeQuandles 1) :=
  isAssociative_iff.2 fun _ _ _ => subsingleton_one.elim _ _

/-- The free quandle `FQ_1` on one generator is commutative, having only one element. -/
theorem isCommutative_one : IsCommutative (FreeQuandles 1) :=
  isCommutative_iff.2 fun _ _ => subsingleton_one.elim _ _

/-- The free quandle `FQ_1` on one generator is unital: its only element `x_1` satisfies
`x_1 ▷ x_1 = x_1`. -/
theorem isUnital_one : Properties.IsUnital (FreeQuandles 1) :=
  isUnital_of_one (conj 0 1) fun _ => ⟨subsingleton_one.elim _ _, subsingleton_one.elim _ _⟩

/-- Right multiplication in `FQ_k` is injective: `u ▷ v = u' ▷ v` forces `u = u'`, since
conjugation by `v` is injective. -/
theorem mul_right_injective (v : FreeQuandles k) :
    Function.Injective fun u : FreeQuandles k => u * v :=
  fun u u' h => ext_val (by
    have := congrArg val h
    simp only [val_mul] at this
    exact mul_left_cancel (mul_right_cancel this))

/-- The power `x_2^m` acts on `ℤ` as the translation by `m`. -/
theorem rep_x2_pow (hk : 2 ≤ k) (m : ℕ) (n : ℤ) : rep k (of ⟨1, hk⟩ ^ m) n = n + m := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, _root_.map_mul, Equiv.Perm.mul_apply, rep_x2, ih]
    push_cast
    ring

/-- The inverse of `x_2^m` acts on `ℤ` as the translation by `-m`. -/
theorem rep_x2_pow_inv (hk : 2 ≤ k) (m : ℕ) (n : ℤ) :
    rep k (of ⟨1, hk⟩ ^ m)⁻¹ n = n - m := by
  rw [_root_.map_inv, Equiv.Perm.inv_eq_iff_eq, rep_x2_pow]
  ring

/-- For `k ≥ 2` the free quandle `FQ_k` is infinite: the conjugates `x_2^{-m} x_1 x_2^m` are
distinct, since their permutations of `ℤ` send `0` to `-2m`. -/
theorem not_finite (hk : 2 ≤ k) : ¬ Finite (FreeQuandles k) := by
  rw [not_finite_iff_infinite]
  refine Infinite.of_injective (fun m : ℕ => conj ⟨0, by omega⟩ (of ⟨1, hk⟩ ^ m)) fun m n h => ?_
  have := congrArg (fun u : FreeQuandles k => rep k (val u) 0) h
  simp only [val_conj, _root_.map_mul, Equiv.Perm.mul_apply, rep_x2_pow, rep_x1 hk,
    rep_x2_pow_inv] at this
  omega

/-- The element `x_i = 1⁻¹ x_i 1` of `FQ_k`. -/
abbrev gen (i : Fin k) : FreeQuandles k := conj i 1

/-- For `k ≥ 2` the free quandle `FQ_k` is not associative: `(x_1 ▷ x_2) ▷ x_2 = x_2⁻² x_1 x_2²`
and `x_1 ▷ (x_2 ▷ x_2) = x_2⁻¹ x_1 x_2`, whose permutations send `0` to `-4` and `-2`. -/
theorem not_isAssociative (hk : 2 ≤ k) : ¬ IsAssociative (FreeQuandles k) := by
  refine not_isAssociative_of (x := gen ⟨0, by omega⟩) (y := gen ⟨1, hk⟩) (z := gen ⟨1, hk⟩)
    fun h => ?_
  have := congrArg (fun u : FreeQuandles k => rep k (val u) 0) h
  simp only [val_mul, val_conj, inv_one, mul_one, one_mul, mul_inv_rev, inv_inv, _root_.map_mul,
    Equiv.Perm.mul_apply, rep_x1 hk, rep_x2, rep_x2_inv] at this
  omega

/-- For `k ≥ 2` the free quandle `FQ_k` is not commutative: `x_1 ▷ x_2 = x_2⁻¹ x_1 x_2` and
`x_2 ▷ x_1 = x_1⁻¹ x_2 x_1`, whose permutations send `0` to `-2` and `-1`. -/
theorem not_isCommutative (hk : 2 ≤ k) : ¬ IsCommutative (FreeQuandles k) := by
  refine not_isCommutative_of (x := gen ⟨0, by omega⟩) (y := gen ⟨1, hk⟩) fun h => ?_
  have := congrArg (fun u : FreeQuandles k => rep k (val u) 0) h
  simp only [val_mul, val_conj, inv_one, mul_one, one_mul, _root_.map_mul, Equiv.Perm.mul_apply,
    rep_x1 hk, rep_x2, rep_x1_inv hk, rep_x2_inv] at this
  omega

end Catalogue.FreeQuandles
