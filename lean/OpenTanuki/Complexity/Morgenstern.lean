import OpenTanuki.Complexity.StraightLine
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! A determinant bound for linear straight-line programs with bounded scalars.
One addition or subtraction can double the bound on all minors of the wire matrix.
A scalar multiplication enlarges the bound by at most the norm of the scalar or one. -/

namespace OpenTanuki

open Matrix Finset

variable {F : Type*} [NormedField F] {m n q : ℕ}

namespace Matrix

/-- All square submatrices of a matrix have determinant norm at most the given bound. -/
def MinorsBounded (A : Matrix (Fin m) (Fin n) F) (b : ℝ) : Prop :=
  ∀ (q : ℕ) (rows : Fin q → Fin m) (cols : Fin q → Fin n), ‖(A.submatrix rows cols).det‖ ≤ b

private theorem unit_smul_norm (u : ℤˣ) (x : F) : ‖u • x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Every minor of the input identity matrix has determinant norm at most one. -/
theorem minorsBounded_one : MinorsBounded (1 : Matrix (Fin n) (Fin n) F) 1 := by
  classical
  intro q rows cols
  let A := (1 : Matrix (Fin n) (Fin n) F).submatrix rows cols
  change ‖A.det‖ ≤ 1
  by_cases hr : Function.Injective rows
  · have term_zero (σ : Equiv.Perm (Fin q)) (hσ : ¬ ∀ i, rows (σ i) = cols i) :
        (∏ i, A (σ i) i) = 0 := by
      push Not at hσ
      obtain ⟨i, hi⟩ := hσ
      exact Finset.prod_eq_zero (mem_univ i) (by simp [A, hi])
    by_cases he : ∃ σ : Equiv.Perm (Fin q), ∀ i, rows (σ i) = cols i
    · obtain ⟨σ, hσ⟩ := he
      rw [Matrix.det_apply, Finset.sum_eq_single σ]
      · rw [unit_smul_norm]
        simp [A, Matrix.one_apply, hσ]
      · intro τ _ hτ
        rw [term_zero τ (fun h => hτ (Equiv.ext fun i => hr ((h i).trans (hσ i).symm))), smul_zero]
      · simp
    · have hz : A.det = 0 := by
        rw [Matrix.det_apply]
        exact Finset.sum_eq_zero fun σ _ => by rw [term_zero σ (fun h => he ⟨σ, h⟩), smul_zero]
      simp [hz]
  · obtain ⟨i, j, h, hne⟩ := Function.not_injective_iff.mp hr
    have hz : A.det = 0 := Matrix.det_zero_of_row_eq hne (by
      funext k
      change (1 : Matrix (Fin n) (Fin n) F) (rows i) (cols k) = (1 : Matrix (Fin n) (Fin n) F) (rows j) (cols k)
      rw [h])
    simp [hz]

private theorem minorsBounded_snoc_of_update {A : Matrix (Fin m) (Fin n) F} {b c : ℝ}
    (h : MinorsBounded A b) (hbc : b ≤ c) (hc : 0 ≤ c) (a : Fin n → F)
    (hupdate : ∀ (q : ℕ) (M : Matrix (Fin q) (Fin q) F) (i : Fin q) (cols : Fin q → Fin n),
      (∀ j : Fin m, ‖(M.updateRow i (A j ∘ cols)).det‖ ≤ b) →
        ‖(M.updateRow i (a ∘ cols)).det‖ ≤ c) : MinorsBounded (Fin.snoc A a) c := by
  classical
  intro q rows cols
  let f : Fin (m + 1) → Fin n → F := Fin.snoc (fun i j => A i j) a
  let B : Matrix (Fin q) (Fin q) F := fun i j => f (rows i) (cols j)
  have fold (x : Fin m) : f x.castSucc = A x := Fin.snoc_castSucc _ _ _
  have flast : f (Fin.last m) = a := Fin.snoc_last _ _
  change ‖B.det‖ ≤ c
  by_cases hn : ∃ i, rows i = Fin.last m
  · obtain ⟨i, hi⟩ := hn
    by_cases hd : ∃ j, j ≠ i ∧ rows j = Fin.last m
    · obtain ⟨j, hj, hj'⟩ := hd
      rw [Matrix.det_zero_of_row_eq hj (show B j = B i by
        funext l
        change f (rows j) (cols l) = f (rows i) (cols l)
        rw [hj', hi]), norm_zero]
      exact hc
    · have hnot (j : Fin q) (hj : j ≠ i) : rows j ≠ Fin.last m := fun h => hd ⟨j, hj, h⟩
      have hreplace (j : Fin m) : ‖(B.updateRow i (A j ∘ cols)).det‖ ≤ b := by
        let pick (k : Fin q) : Fin m := if hk : k = i then j else (rows k).castLT (Fin.val_lt_last (hnot k hk))
        have he : B.updateRow i (A j ∘ cols) = A.submatrix pick cols := by
          funext k l
          by_cases hk : k = i
          · subst k
            simp [pick]
          · rw [Matrix.updateRow_ne hk]
            change f (rows k) (cols l) = A (pick k) (cols l)
            have hpick : (pick k).castSucc = rows k := by simp [pick, hk]
            rw [← hpick, fold]
        rw [he]
        exact h q pick cols
      have hr : a ∘ cols = B i := by
        funext l
        change a (cols l) = f (rows i) (cols l)
        rw [hi, flast]
      simpa only [hr, Matrix.updateRow_eq_self] using hupdate q B i cols hreplace
  · let pick (i : Fin q) : Fin m := (rows i).castLT (Fin.val_lt_last (fun hi => hn ⟨i, hi⟩))
    have he : B = A.submatrix pick cols := by
      funext i j
      change f (rows i) (cols j) = A (pick i) (cols j)
      rw [show rows i = (pick i).castSucc from (Fin.castSucc_castLT ..).symm, fold]
    rw [he]
    exact (h q pick cols).trans hbc

theorem MinorsBounded.snoc_zero {A : Matrix (Fin m) (Fin n) F} {b : ℝ}
    (h : MinorsBounded A b) (hb : 0 ≤ b) : MinorsBounded (Fin.snoc A 0) b :=
  minorsBounded_snoc_of_update h le_rfl hb 0 fun q M i cols _ => by
    rw [Matrix.det_eq_zero_of_row_eq_zero i (by simp), norm_zero]
    exact hb

/-- Appending a linear combination of two rows multiplies the minor bound by at most the
sum of the two coefficient norms or one. -/
theorem MinorsBounded.snoc_linear {A : Matrix (Fin m) (Fin n) F} {b : ℝ}
    (h : MinorsBounded A b) (hb : 0 ≤ b) (i j : Fin m) (α β : F) :
    MinorsBounded (Fin.snoc A (α • A i + β • A j)) (max 1 (‖α‖ + ‖β‖) * b) := by
  apply minorsBounded_snoc_of_update h
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (‖α‖ + ‖β‖)) hb
  · positivity
  · intro q M k cols ht
    change ‖(M.updateRow k (α • (A i ∘ cols) + β • (A j ∘ cols))).det‖ ≤ _
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]
    calc
      _ ≤ ‖α‖ * ‖(M.updateRow k (A i ∘ cols)).det‖ +
          ‖β‖ * ‖(M.updateRow k (A j ∘ cols)).det‖ := by
            rw [← norm_mul, ← norm_mul]
            exact norm_add_le _ _
      _ ≤ (‖α‖ + ‖β‖) * b := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (ht i) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (ht j) (norm_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hb

end Matrix

namespace StraightLine

open MvPolynomial

namespace Program

/-- A bounded linear program uses constants, sums, differences, and scalar multiplications
whose coefficients have norm at most `c`. -/
def BoundedLinear (c : ℝ) : {m : ℕ} → Program F n m → Prop
  | _, .input => True
  | _, .step P ins => P.BoundedLinear c ∧ match ins with
    | .const _ | .add _ _ | .sub _ _ => True
    | .smul a _ => ‖a‖ ≤ c
    | .mul _ _ => False

/-- The coefficients of degree one in the wire values, one row per wire. -/
noncomputable def linearCoefficients (P : Program F n m) : Matrix (Fin m) (Fin n) F :=
  fun i j => (P.run X i).coeff (Finsupp.single j 1)

private theorem coeff_X_at (i j : Fin n) :
    (X i : MvPolynomial (Fin n) F).coeff (Finsupp.single j 1) = if i = j then 1 else 0 := by
  simp only [MvPolynomial.coeff_X, (Finsupp.single_left_injective one_ne_zero).eq_iff]

private theorem linearCoefficients_input : (Program.input : Program F n n).linearCoefficients = 1 := by
  funext i j
  simpa only [linearCoefficients, run, Matrix.one_apply] using coeff_X_at (F := F) i j

private theorem linearCoefficients_step (P : Program F n m) (ins : Instr F m) :
    (P.step ins).linearCoefficients = Fin.snoc (α := fun _ => Fin n → F) (fun i j => P.linearCoefficients i j) (fun j =>
      (ins.eval (P.run X)).coeff (Finsupp.single j 1)) := by
  funext i j
  refine Fin.lastCases ?_ (fun k => ?_) i <;> simp only [linearCoefficients, run, Fin.snoc_castSucc, Fin.snoc_last]

/-- In a bounded linear program, every minor of the wire matrix has determinant norm at most
`2 ^ additions * c ^ scalarOperations`, for a scalar bound `c ≥ 1`. -/
theorem minorsBounded_linearCoefficients (c : ℝ) (hc : 1 ≤ c) (P : Program F n m) (h : P.BoundedLinear c) :
    Matrix.MinorsBounded P.linearCoefficients
      ((2 : ℝ) ^ P.cost Costs.additive * c ^ P.cost Costs.scalar) := by
  induction P with
  | input => simpa only [linearCoefficients_input, cost, pow_zero, mul_one] using Matrix.minorsBounded_one (F := F) (n := n)
  | @step m P ins ih =>
    let b := (2 : ℝ) ^ P.cost Costs.additive * c ^ P.cost Costs.scalar
    have hP : P.BoundedLinear c := h.1
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hmin : Matrix.MinorsBounded P.linearCoefficients b := ih hP
    rw [linearCoefficients_step]
    cases ins with
    | const a =>
      have he : (fun j : Fin n => ((Instr.const a).eval (P.run (X : Fin n → MvPolynomial (Fin n) F))).coeff
          (Finsupp.single j 1)) = 0 := by
        funext j
        change (C a : MvPolynomial (Fin n) F).coeff (Finsupp.single j 1) = 0
        exact MvPolynomial.coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero) a
      rw [he]
      change Matrix.MinorsBounded (Fin.snoc P.linearCoefficients 0) b
      exact hmin.snoc_zero hb
    | add i j =>
      have he : (fun k : Fin n => ((Instr.add i j : Instr F m).eval (P.run X)).coeff (Finsupp.single k 1)) =
          (1 : F) • P.linearCoefficients i + (1 : F) • P.linearCoefficients j := by
        funext k
        simp [Instr.eval, linearCoefficients]
      rw [he]
      have hnew := hmin.snoc_linear hb i j (1 : F) (1 : F)
      norm_num [norm_one, b, cost, Instr.cost, Costs.additive, Costs.scalar, pow_succ, mul_comm, mul_left_comm] at hnew ⊢
      exact hnew
    | sub i j =>
      have he : (fun k : Fin n => ((Instr.sub i j : Instr F m).eval (P.run X)).coeff (Finsupp.single k 1)) =
          (1 : F) • P.linearCoefficients i + (-1 : F) • P.linearCoefficients j := by
        funext k
        simp [Instr.eval, linearCoefficients, sub_eq_add_neg]
      rw [he]
      have hnew := hmin.snoc_linear hb i j (1 : F) (-1 : F)
      norm_num [norm_one, b, cost, Instr.cost, Costs.additive, Costs.scalar, pow_succ, mul_comm, mul_left_comm] at hnew ⊢
      exact hnew
    | smul a i =>
      have ha : ‖a‖ ≤ c := h.2
      have he : (fun k : Fin n => ((Instr.smul a i).eval (P.run X)).coeff (Finsupp.single k 1)) =
          a • P.linearCoefficients i + (0 : F) • P.linearCoefficients i := by
        funext k
        simp [Instr.eval, linearCoefficients]
      rw [he]
      intro q rows cols
      refine ((hmin.snoc_linear hb i i a (0 : F)) q rows cols).trans ?_
      simp only [norm_zero, add_zero]
      change max 1 ‖a‖ * b ≤ (2 : ℝ) ^ P.cost Costs.additive * c ^ (P.cost Costs.scalar + 1)
      calc
        _ ≤ c * b := mul_le_mul_of_nonneg_right (max_le hc ha) hb
        _ = _ := by rw [pow_succ]; dsimp [b]; ring
    | mul i j => exact False.elim h.2

end Program

/-- Morgenstern's determinant bound for a bounded straight-line program computing a linear map. -/
theorem norm_det_le_of_computes_linear (c : ℝ) (hc : 1 ≤ c) (P : Program F n m) (hp : P.BoundedLinear c)
    (A : Matrix (Fin n) (Fin n) F) (outs : Fin n → Fin m)
    (h : P.Computes outs (fun i => ∑ j, A i j • X j)) :
    ‖A.det‖ ≤ (2 : ℝ) ^ P.cost Costs.additive * c ^ P.cost Costs.scalar := by
  have he : P.linearCoefficients.submatrix outs id = A := by
    funext i j
    change (P.run X (outs i)).coeff _ = _
    rw [h i, coeff_sum]
    simp only [coeff_smul, Program.coeff_X_at, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  rw [← he]
  exact P.minorsBounded_linearCoefficients c hc hp n outs id

/-- With scalars of norm at most one, the determinant gives a lower bound on the number of
additions and subtractions. -/
theorem logb_det_le_additive_cost (P : Program F n m) (hp : P.BoundedLinear 1)
    (A : Matrix (Fin n) (Fin n) F) (hA : A.det ≠ 0) (outs : Fin n → Fin m)
    (h : P.Computes outs (fun i => ∑ j, A i j • X j)) :
    Real.logb 2 ‖A.det‖ ≤ P.cost Costs.additive := by
  apply (Real.logb_le_iff_le_rpow (by norm_num) (norm_pos_iff.mpr hA)).mpr
  rw [Real.rpow_natCast]
  simpa using norm_det_le_of_computes_linear 1 le_rfl P hp A outs h

end StraightLine

end OpenTanuki
