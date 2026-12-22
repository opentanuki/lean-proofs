import OpenTanuki.Complexity.Morgenstern
import OpenTanuki.Standard.Convolution
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.IntervalCases

/-! The Walsh-Hadamard matrix of size `2 ^ n` squares to `2 ^ n` times the identity, so its
determinant squares to `2 ^ (n * 2 ^ n)`. Over the real or complex numbers its determinant
therefore has absolute value `2 ^ (n * 2 ^ (n - 1))`, and Morgenstern's bound shows that a
linear program with scalars of absolute value at most one needs at least `n * 2 ^ (n - 1)`
additions and subtractions to compute the Walsh-Hadamard transform. -/

namespace OpenTanuki

open Finset

variable {R : Type*} [CommRing R]

private theorem testBit_eq_digit {n : ℕ} (k : Fin (2 ^ n)) (b : Fin n) :
    k.val.testBit b = decide ((finFunctionFinEquiv.symm k b : ℕ) = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, finFunctionFinEquiv_symm_apply_val]

private theorem walshHadamard_eq_prod (n : ℕ) (i j : Fin (2 ^ n)) :
    (walshHadamard n : Matrix _ _ R) i j =
      ∏ b : Fin n,
        (-1) ^ ((finFunctionFinEquiv.symm i b : ℕ) * (finFunctionFinEquiv.symm j b : ℕ)) := by
  rw [walshHadamard, Finset.prod_pow_eq_pow_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [testBit_eq_digit, testBit_eq_digit]
  have hi := (finFunctionFinEquiv.symm i b).isLt
  have hj := (finFunctionFinEquiv.symm j b).isLt
  generalize (finFunctionFinEquiv.symm i b : ℕ) = u at hi ⊢
  generalize (finFunctionFinEquiv.symm j b : ℕ) = v at hj ⊢
  interval_cases u <;> interval_cases v <;> rfl

private theorem sum_digit (s t : Fin 2) :
    ∑ x : Fin 2, (-1 : R) ^ ((s : ℕ) * x) * (-1) ^ ((x : ℕ) * t) = if s = t then 2 else 0 := by
  fin_cases s <;> fin_cases t <;> simp [Fin.sum_univ_two, one_add_one_eq_two]

/-- The Walsh-Hadamard matrix squares to `2 ^ n` times the identity. -/
theorem walshHadamard_mul_self (n : ℕ) :
    (walshHadamard n : Matrix _ _ R) * walshHadamard n = (2 ^ n : R) • 1 := by
  ext i j
  obtain ⟨u, rfl⟩ := (finFunctionFinEquiv : (Fin n → Fin 2) ≃ Fin (2 ^ n)).surjective i
  obtain ⟨v, rfl⟩ := (finFunctionFinEquiv : (Fin n → Fin 2) ≃ Fin (2 ^ n)).surjective j
  rw [Matrix.mul_apply, ← (finFunctionFinEquiv : (Fin n → Fin 2) ≃ Fin (2 ^ n)).sum_comp]
  simp only [walshHadamard_eq_prod, Equiv.symm_apply_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun b (x : Fin 2) => (-1 : R) ^ ((u b : ℕ) * x) * (-1) ^ ((x : ℕ) * v b))]
  simp only [sum_digit, Matrix.smul_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases huv : u = v
  · subst huv
    simp
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp huv
    simp only [huv, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])

/-- The determinant of the Walsh-Hadamard matrix squares to `2 ^ (n * 2 ^ n)`. -/
theorem det_walshHadamard_sq (n : ℕ) :
    (walshHadamard n : Matrix _ _ R).det ^ 2 = 2 ^ (n * 2 ^ n) := by
  rw [sq, ← Matrix.det_mul, walshHadamard_mul_self, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin, ← pow_mul]

/-- Over the real or complex numbers, the determinant of the Walsh-Hadamard matrix has
absolute value `2 ^ (n * 2 ^ (n - 1))`. -/
theorem norm_det_walshHadamard {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) :
    ‖(walshHadamard n : Matrix _ _ 𝕜).det‖ = 2 ^ (n * 2 ^ (n - 1)) := by
  have h := congrArg norm (det_walshHadamard_sq (R := 𝕜) n)
  rw [norm_pow, norm_pow, RCLike.norm_two] at h
  have hexp : n * 2 ^ n = n * 2 ^ (n - 1) * 2 := by
    rcases n with _ | n
    · rfl
    · rw [Nat.add_sub_cancel, pow_succ, mul_assoc]
  rw [hexp, pow_mul] at h
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

namespace StraightLine

open MvPolynomial

/-- A linear program over the real or complex numbers whose scalar multiplications use scalars
of absolute value at most one, and which computes the Walsh-Hadamard transform of length `2 ^ n`,
uses at least `n * 2 ^ (n - 1)` additions and subtractions. -/
theorem walshHadamard_le_additive_cost {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} (P : Program 𝕜 (2 ^ n) m)
    (hP : P.BoundedLinear 1) (outs : Fin (2 ^ n) → Fin m)
    (h : P.Computes outs fun i => ∑ j, (walshHadamard n : Matrix _ _ 𝕜) i j • X j) :
    n * 2 ^ (n - 1) ≤ P.cost Costs.additive := by
  have hne : (walshHadamard n : Matrix _ _ 𝕜).det ≠ 0 := by
    intro h0
    have hsq := det_walshHadamard_sq (R := 𝕜) n
    rw [h0, zero_pow two_ne_zero] at hsq
    exact pow_ne_zero _ two_ne_zero hsq.symm
  have hb := logb_det_le_additive_cost P hP _ hne outs h
  rw [norm_det_walshHadamard, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hb
  exact_mod_cast hb

end StraightLine

end OpenTanuki
