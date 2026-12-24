import OpenTanuki.RepresentationTheory.Weights

/-! The formal characters of the divided-power weight strings for sl₂. Reindexing the product
of two strings by successive rows and columns gives the tensor-product character identity.
The largest weight distinguishes the characters and their finite linear combinations. -/

namespace OpenTanuki.RepresentationTheory.Sl2

/-- The weight of the element with divided-power index j in the string of highest weight n. -/
def integralWeight (n : ℕ) (j : Fin (n + 1)) : Fin 1 → ℤ :=
  fun _ => (n : ℤ) - 2 * (j.val : ℤ)

/-- The formal character of the string of highest weight n. -/
def formalCharacter (n : ℕ) : FormalCharacter 1 :=
  FormalCharacter.ofWeights (integralWeight n)

private def tensorWeightEquiv (m n : ℕ) :
    (Fin (m + 1) × Fin (n + 1)) ≃ (Σ k : Fin (min m n + 1), Fin (m + n - 2 * k.val + 1)) where
  toFun p :=
    let k := min p.1.val (n - p.2.val)
    have hi := p.1.isLt
    have hj := p.2.isLt
    ⟨⟨k, by omega⟩, ⟨p.1.val + p.2.val - k, by
      change p.1.val + p.2.val - k < m + n - 2 * k + 1
      omega⟩⟩
  invFun p :=
    let k := p.1.val
    let t := p.2.val
    have hk := p.1.isLt
    have ht := p.2.isLt
    (⟨k + (t - (n - k)), by omega⟩, ⟨min t (n - k), by omega⟩)
  left_inv p := by
    have hi := p.1.isLt
    have hj := p.2.isLt
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv p := by
    have hk := p.1.isLt
    have ht := p.2.isLt
    apply Sigma.ext
    · apply Fin.ext
      dsimp
      omega
    · refine (Fin.heq_ext_iff (by dsimp; omega)).2 ?_
      dsimp
      omega

private theorem tensorWeightEquiv_preservesWeight (m n : ℕ) (p : Fin (m + 1) × Fin (n + 1)) :
    integralWeight m p.1 + integralWeight n p.2 =
      integralWeight (m + n - 2 * (tensorWeightEquiv m n p).1.val) (tensorWeightEquiv m n p).2 := by
  funext j
  have hi := p.1.isLt
  have hj := p.2.isLt
  simp only [integralWeight, Pi.add_apply, tensorWeightEquiv, Equiv.coe_fn_mk]
  omega

/-- The Laurent polynomial of the tensor product is the sum of the strings of highest weights
m + n, m + n − 2, through the absolute difference of m and n. -/
theorem formalCharacter_laurent_mul (m n : ℕ) :
    (formalCharacter m).laurent * (formalCharacter n).laurent =
      ∑ k : Fin (min m n + 1), (formalCharacter (m + n - 2 * k.val)).laurent := by
  simp only [formalCharacter, FormalCharacter.laurent_ofWeights, Finset.sum_mul, Finset.mul_sum,
    AddMonoidAlgebra.single_mul_single, mul_one]
  let g (p : Fin (m + 1) × Fin (n + 1)) : AddMonoidAlgebra ℕ (Fin 1 → ℤ) :=
    AddMonoidAlgebra.single (integralWeight m p.1 + integralWeight n p.2) 1
  have hg : (∑ j : Fin (n + 1), ∑ i : Fin (m + 1), g (i, j)) = ∑ p, g p := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  change (∑ j : Fin (n + 1), ∑ i : Fin (m + 1), g (i, j)) = _
  rw [hg]
  let f (p : Σ k : Fin (min m n + 1), Fin (m + n - 2 * k.val + 1)) :
      AddMonoidAlgebra ℕ (Fin 1 → ℤ) :=
    AddMonoidAlgebra.single (integralWeight (m + n - 2 * p.1.val) p.2) 1
  change _ = ∑ k, ∑ j, f ⟨k, j⟩
  rw [← Fintype.sum_sigma f, ← Equiv.sum_comp (tensorWeightEquiv m n) f]
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (fun w => AddMonoidAlgebra.single w (1 : ℕ))
    (tensorWeightEquiv_preservesWeight m n p)

/-- The coefficient of the highest weight is one. -/
@[simp] theorem formalCharacter_apply_highest (n : ℕ) :
    formalCharacter n (fun _ => (n : ℤ)) = 1 := by
  have h (j : Fin (n + 1)) : integralWeight n j = (fun _ => (n : ℤ)) ↔ j = 0 := by
    constructor
    · intro hh
      apply Fin.ext
      have hz := congrFun hh (0 : Fin 1)
      simp only [integralWeight, Fin.val_zero] at hz ⊢
      omega
    · rintro rfl
      funext i
      simp [integralWeight]
  have hs : (Finset.univ.filter fun j : Fin (n + 1) => j = 0) = {0} := by
    ext j
    simp
  simp [formalCharacter, FormalCharacter.ofWeights, h, hs]

/-- The formal character has zero coefficient at any weight above its highest weight. -/
theorem formalCharacter_apply_eq_zero_of_lt {n : ℕ} {z : ℤ} (hz : (n : ℤ) < z) :
    formalCharacter n (fun _ => z) = 0 := by
  have h (j : Fin (n + 1)) : integralWeight n j ≠ (fun _ => z) := by
    intro hh
    have he := congrFun hh (0 : Fin 1)
    simp only [integralWeight] at he
    omega
  simp [formalCharacter, FormalCharacter.ofWeights, h]

/-- Highest weights distinguish the characters and determine the coefficients of any finite
nonnegative sum of them. -/
theorem formalCharacter_laurent_linearIndependent :
    LinearIndependent ℕ (fun n => (formalCharacter n).laurent) := by
  apply linearIndependent_iff'ₛ.mpr
  intro s a b he j hj
  by_contra hneq
  let D := s.filter fun i => a i ≠ b i
  have hD : D.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hneq⟩⟩
  let m := D.max' hD
  have hm : m ∈ s ∧ a m ≠ b m := Finset.mem_filter.mp (D.max'_mem hD)
  let weightAtMax : Fin 1 → ℤ := fun _ => (m : ℤ)
  have hEval := congrArg (fun c : AddMonoidAlgebra ℕ (Fin 1 → ℤ) => c.coeff weightAtMax) he
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, FormalCharacter.laurent] at hEval
  have hRest : (∑ i ∈ s.erase m, a i * formalCharacter i weightAtMax) =
      ∑ i ∈ s.erase m, b i * formalCharacter i weightAtMax := by
    apply Finset.sum_congr rfl
    intro i hi
    have him : i ≠ m := (Finset.mem_erase.mp hi).1
    by_cases hmi : m < i
    · have hEq : a i = b i := by
        by_contra hiEq
        have hiD : i ∈ D := Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hi).2, hiEq⟩
        exact (not_lt_of_ge (D.le_max' i hiD)) hmi
      rw [hEq]
    · have hil : (i : ℤ) < m := by omega
      rw [formalCharacter_apply_eq_zero_of_lt hil, mul_zero, mul_zero]
  have ha := Finset.sum_erase_add s (fun i => a i * formalCharacter i weightAtMax) hm.1
  have hb := Finset.sum_erase_add s (fun i => b i * formalCharacter i weightAtMax) hm.1
  rw [← ha, ← hb, hRest] at hEval
  change (_ + a m * formalCharacter m (fun _ => (m : ℤ))) =
    (_ + b m * formalCharacter m (fun _ => (m : ℤ))) at hEval
  rw [formalCharacter_apply_highest, mul_one, mul_one] at hEval
  exact hm.2 (Nat.add_left_cancel hEval)

end OpenTanuki.RepresentationTheory.Sl2
