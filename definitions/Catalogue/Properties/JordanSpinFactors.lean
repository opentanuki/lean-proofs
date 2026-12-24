import Catalogue.JordanSpinFactors
import Catalogue.Properties.Families.JordanAlgebras

/-! The properties of the Jordan spin factors `J(F^m) = F ⊕ F^m`, with the product
`(a, u) ∘ (b, v) = (ab + u · v, av + bu)`, that the record O000232 asserts.

* `J(F^m)` is commutative (`isCommutative`) and unital, with identity `(1, 0)` (`isUnital`), over
  every field.
* `J(F^m)` is a Jordan algebra over every field (`isJordan`), with no condition on the
  characteristic: `x ∘ x = 2a x + (u · u - a^2)(1, 0)` for `x = (a, u)` (`mul_self_eq`), so the
  Jordan identity follows from commutativity.
* `J(F^m)` is simple for `m ≥ 2` over every field (`isSimple`), again with no condition on the
  characteristic. A nonzero ideal `I` contains `(1, 0)`: if `x = (a, u) ∈ I` has `u_o ≠ 0`, then
  `(x ∘ e_o) ∘ e_q = u_o e_q` for every `q ∉ {0, o}`, and `e_q ∘ e_q = (1, 0)`; otherwise
  `x = (a, 0)` with `a ≠ 0`. -/

namespace Catalogue.JordanSpinFactors

open OpenTanuki Properties Nonassoc

variable {m : ℕ} {F : Type*} [Field F]

/-- The coordinate `0` of a product is the dot product `∑ i, x_i y_i`. -/
theorem mul_apply_zero (x y : JordanSpinFactors m F) : (x * y) 0 = ∑ i, x i * y i := by
  rw [StructAlg.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Tensor.spinFactor, Fin.val_zero, ↓reduceIte, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- The coordinate `o ≠ 0` of a product is `x_0 y_o + x_o y_0`. -/
theorem mul_apply_ne_zero (x y : JordanSpinFactors m F) {o : Fin (m + 1)} (ho : o ≠ 0) :
    (x * y) o = x 0 * y o + x o * y 0 := by
  have hT : ∀ i j : Fin (m + 1), Tensor.spinFactor F m i j o =
      (if i = 0 then (if j = o then 1 else 0) else 0) +
        (if j = 0 then (if i = o then 1 else 0) else 0) := by
    intro i j
    have ho' : (o : ℕ) ≠ 0 := fun h => ho (Fin.ext h)
    have ho'' : (0 : Fin (m + 1)) ≠ o := fun h => ho h.symm
    simp only [Tensor.spinFactor, ho', ↓reduceIte, Fin.val_eq_zero_iff]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp_all
  rw [StructAlg.mul_apply]
  simp only [hT, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- For every `m` and every field `F`, the spin factor `J(F^m)` is commutative. -/
theorem isCommutative (m : ℕ) (F : Type*) [Field F] : IsCommutative (JordanSpinFactors m F) :=
  isCommutative_iff.2 fun x y => StructAlg.ext fun o => by
    by_cases ho : o = 0
    · subst ho
      rw [mul_apply_zero, mul_apply_zero]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · rw [mul_apply_ne_zero x y ho, mul_apply_ne_zero y x ho]
      ring

/-- The basis element `(1, 0)` is a two-sided identity. -/
theorem basis_zero_mul (x : JordanSpinFactors m F) :
    StructAlg.basis 0 * x = x ∧ x * StructAlg.basis 0 = x := by
  constructor <;> refine StructAlg.ext fun o => ?_ <;> by_cases ho : o = 0
  · subst ho
    rw [mul_apply_zero, Finset.sum_eq_single 0 (fun b _ hb => by
      rw [StructAlg.basis_apply, ite_eq_right (Ne.symm hb), zero_mul]) (by simp)]
    simp [StructAlg.basis_apply]
  · rw [mul_apply_ne_zero _ _ ho]
    simp [StructAlg.basis_apply, Ne.symm ho]
  · subst ho
    rw [mul_apply_zero, Finset.sum_eq_single 0 (fun b _ hb => by
      rw [StructAlg.basis_apply, ite_eq_right (Ne.symm hb), mul_zero]) (by simp)]
    simp [StructAlg.basis_apply]
  · rw [mul_apply_ne_zero _ _ ho]
    simp [StructAlg.basis_apply, Ne.symm ho]

/-- For every `m` and every field `F`, `J(F^m)` is unital, with identity `(1, 0)`. -/
theorem isUnital (m : ℕ) (F : Type*) [Field F] : Properties.IsUnital (JordanSpinFactors m F) :=
  ⟨⟨StructAlg.basis 0, basis_zero_mul⟩⟩

/-- The square of `x = (a, u)` is `x ∘ x = 2a x + (u · u - a^2)(1, 0)`, written with
`∑ i, x_i^2 = a^2 + u · u`. -/
theorem mul_self_eq (x : JordanSpinFactors m F) :
    x * x = (2 * x 0) • x + (∑ i, x i * x i - 2 * x 0 * x 0) • StructAlg.basis 0 := by
  refine StructAlg.ext fun o => ?_
  by_cases ho : o = 0
  · subst ho
    rw [mul_apply_zero]
    simp [StructAlg.basis_apply]
  · rw [mul_apply_ne_zero x x ho]
    simp [StructAlg.basis_apply, Ne.symm ho]
    ring

/-- For every `m` and every field `F`, of any characteristic, `J(F^m)` is a Jordan algebra. -/
theorem isJordan (m : ℕ) (F : Type*) [Field F] : IsJordan (JordanSpinFactors m F) :=
  JordanAlgebras.isJordan_of_mul_self_eq (R := F) (StructAlg.basis 0) basis_zero_mul
    (isCommutative_iff.1 (isCommutative m F)) fun x => ⟨_, _, mul_self_eq x⟩

/-- The product `x ∘ e_o` for `o ≠ 0` is `x_o (1, 0) + x_0 e_o`. -/
private theorem mul_basis_ne_zero (x : JordanSpinFactors m F) {o : Fin (m + 1)} (ho : o ≠ 0) :
    x * StructAlg.basis o = x o • StructAlg.basis 0 + x 0 • StructAlg.basis o := by
  refine StructAlg.ext fun p => ?_
  by_cases hp : p = 0
  · subst hp
    rw [mul_apply_zero, Finset.sum_eq_single o (fun b _ hb => by
      rw [StructAlg.basis_apply, ite_eq_right (Ne.symm hb), mul_zero]) (by simp)]
    simp [StructAlg.basis_apply, ho]
  · rw [mul_apply_ne_zero _ _ hp]
    simp [StructAlg.basis_apply, Ne.symm hp, ho]

/-- For every `m ≥ 2` and every field `F`, of any characteristic, `J(F^m)` is simple: its only
two-sided ideals are `0` and `J(F^m)`. -/
theorem isSimple {m : ℕ} (hm : 2 ≤ m) (F : Type*) [Field F] : IsSimple (JordanSpinFactors m F) := by
  set e : JordanSpinFactors m F := StructAlg.basis 0
  have he0 : e ≠ 0 := fun h => by
    have := congrArg (fun v : JordanSpinFactors m F => v 0) h
    simp [e, StructAlg.basis_apply] at this
  -- an ideal containing `e` is everything, and ideals are closed under scalars
  have htop : ∀ I : TwoSidedIdeal (JordanSpinFactors m F), e ∈ I → I = ⊤ := fun I hI =>
    TwoSidedIdeal.ext fun y => ⟨fun _ => trivial, fun _ => by
      rw [← (basis_zero_mul y).2]
      exact I.mul_mem_left _ _ hI⟩
  have hsmul : ∀ (I : TwoSidedIdeal (JordanSpinFactors m F)) (r : F) a, a ∈ I → r • a ∈ I :=
    fun I r a ha => by
      rw [← (basis_zero_mul a).1, ← smul_mul_assoc]
      exact I.mul_mem_left _ _ ha
  unfold IsSimple
  refine ⟨{ toNontrivial := ⟨⟨⊥, ⊤, fun h => he0 ?_⟩⟩, eq_bot_or_eq_top := fun I => ?_ }⟩
  · have : e ∈ (⊥ : TwoSidedIdeal (JordanSpinFactors m F)) := by rw [h]; trivial
    exact (TwoSidedIdeal.mem_bot _).1 this
  by_cases hI : ∀ x ∈ I, x = 0
  · exact Or.inl (TwoSidedIdeal.ext fun x => ⟨fun hx => (TwoSidedIdeal.mem_bot _).2 (hI x hx),
      fun hx => by rw [(TwoSidedIdeal.mem_bot _).1 hx]; exact I.zero_mem⟩)
  push Not at hI
  obtain ⟨x, hx, hx0⟩ := hI
  refine Or.inr (htop I ?_)
  by_cases hu : ∃ o, o ≠ 0 ∧ x o ≠ 0
  · obtain ⟨o, ho, hxo⟩ := hu
    -- an index `q ∉ {0, o}`, which exists since `m ≥ 2`
    obtain ⟨q, hq0, hqo⟩ : ∃ q : Fin (m + 1), q ≠ 0 ∧ q ≠ o := by
      by_cases h1 : (o : ℕ) = 1
      · exact ⟨⟨2, by omega⟩, fun h => by simp [Fin.ext_iff] at h,
          fun h => by rw [Fin.ext_iff] at h; simp at h; omega⟩
      · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h,
          fun h => h1 (by rw [Fin.ext_iff] at h; simp at h; omega)⟩
    have h1 : x * StructAlg.basis o * StructAlg.basis q = x o • StructAlg.basis q := by
      rw [mul_basis_ne_zero x ho, add_mul, smul_mul_assoc, smul_mul_assoc,
        (basis_zero_mul _).1]
      have h2 : (StructAlg.basis o : JordanSpinFactors m F) * StructAlg.basis q = 0 := by
        rw [mul_basis_ne_zero _ hq0]
        simp [StructAlg.basis_apply, Ne.symm hqo, ho]
      rw [h2, smul_zero, add_zero]
    have hq : StructAlg.basis q ∈ I := by
      have := hsmul I (x o)⁻¹ _ (I.mul_mem_right (x * StructAlg.basis o) (StructAlg.basis q)
        (I.mul_mem_right x (StructAlg.basis o) hx))
      rwa [h1, smul_smul, inv_mul_cancel₀ hxo, one_smul] at this
    have hqq : (StructAlg.basis q : JordanSpinFactors m F) * StructAlg.basis q = e := by
      rw [mul_basis_ne_zero _ hq0]
      simp [e, StructAlg.basis_apply, hq0]
    rw [← hqq]
    exact I.mul_mem_right _ _ hq
  · push Not at hu
    have hx0' : x 0 ≠ 0 := fun h => hx0 (StructAlg.ext fun o => by
      by_cases ho : o = 0
      · rw [ho, h]; rfl
      · exact hu o ho)
    have hxe : x = x 0 • e := StructAlg.ext fun o => by
      by_cases ho : o = 0
      · subst ho; simp [e, StructAlg.basis_apply]
      · simp [e, StructAlg.basis_apply, Ne.symm ho, hu o ho]
    have hx' : x 0 • e ∈ I := by rw [← hxe]; exact hx
    have := hsmul I (x 0)⁻¹ _ hx'
    rwa [smul_smul, inv_mul_cancel₀ hx0', one_smul] at this

end Catalogue.JordanSpinFactors
