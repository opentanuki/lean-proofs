import Catalogue.Maps.HaarWaveletTransform
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Checks of the definition of M001274 against the record, with values computed outside Lean
from the record's recurrence: the transform with `m = 2` of a general sequence of length 4 and
the transform with `m = 3` of `(1, 2, …, 8)`, which is
`(9√2, -4√2, -2, -2, -√2/2, -√2/2, -√2/2, -√2/2)`. -/

namespace Catalogue.Tests.HaarWaveletTransform

open Catalogue

/-- The approximation coefficients of level `0` are the sequence extended by zero. -/
theorem approx_zero (m : ℕ) (x : Fin (2 ^ m) → ℝ) (t : ℕ) :
    haarApproximation m 0 x t = if h : t < 2 ^ m then x ⟨t, h⟩ else 0 := by
  by_cases h : t < 2 ^ m <;> simp [haarApproximation, h]

/-- The recurrence of the approximation coefficients. -/
theorem approx_pos (m l : ℕ) (hl : 0 < l) (x : Fin (2 ^ m) → ℝ) (t : ℕ) :
    haarApproximation m l x t = (Real.sqrt 2)⁻¹ *
      (haarApproximation m (l - 1) x (2 * t) + haarApproximation m (l - 1) x (2 * t + 1)) := by
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  simp [haarApproximation, LinearMap.funLeft_apply]

/-- The detail coefficients. -/
theorem detail_apply (m l : ℕ) (x : Fin (2 ^ m) → ℝ) (t : ℕ) :
    haarDetail m l x t = (Real.sqrt 2)⁻¹ *
      (haarApproximation m (l - 1) x (2 * t) - haarApproximation m (l - 1) x (2 * t + 1)) := by
  simp [haarDetail, LinearMap.funLeft_apply]

/-- Values of `⌊log_2 p⌋` for `1 ≤ p ≤ 7`. -/
theorem log2 : Nat.log 2 1 = 0 ∧ Nat.log 2 2 = 1 ∧ Nat.log 2 3 = 1 ∧ Nat.log 2 4 = 2 ∧
    Nat.log 2 5 = 2 ∧ Nat.log 2 6 = 2 ∧ Nat.log 2 7 = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)

/-- `(1/√2)^2 = 1/2`. -/
theorem inv_sqrt_two_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]

/-- With `m = 2`, the output is `((x_0 + x_1 + x_2 + x_3)/2, (x_0 + x_1 - x_2 - x_3)/2,
(x_0 - x_1)/√2, (x_2 - x_3)/√2)`. -/
example (x : Fin (2 ^ 2) → ℝ) : haarWaveletTransform 2 x =
    ![(x 0 + x 1 + x 2 + x 3) / 2, (x 0 + x 1 - x 2 - x 3) / 2, (x 0 - x 1) / Real.sqrt 2,
      (x 2 - x 3) / Real.sqrt 2] := by
  obtain ⟨l1, l2, l3, -⟩ := log2
  funext p
  fin_cases p
  · simp [haarWaveletTransform, approx_pos 2 2 (by norm_num), approx_pos 2 1 (by norm_num),
      approx_zero 2]
    linear_combination (x 0 + x 1 + x 2 + x 3) * inv_sqrt_two_sq
  · simp [haarWaveletTransform, approx_pos 2 1 (by norm_num), detail_apply 2, approx_zero 2, l1]
    linear_combination (x 0 + x 1 - x 2 - x 3) * inv_sqrt_two_sq
  · simp [haarWaveletTransform, detail_apply 2, approx_zero 2, l2]
    ring
  · simp [haarWaveletTransform, detail_apply 2, approx_zero 2, l3]
    ring

/-- With `m = 3`, the transform of `(1, 2, …, 8)` is
`(36 s^3, -16 s^3, -2, -2, -s, -s, -s, -s)` with `s := 1/√2`, which is
`(9√2, -4√2, -2, -2, -√2/2, -√2/2, -√2/2, -√2/2)`. -/
example : haarWaveletTransform 3 ![1, 2, 3, 4, 5, 6, 7, 8] =
    ![36 * (Real.sqrt 2)⁻¹ ^ 3, -16 * (Real.sqrt 2)⁻¹ ^ 3, -2, -2, -(Real.sqrt 2)⁻¹,
      -(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹] := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := log2
  funext p
  fin_cases p
  · simp [haarWaveletTransform, approx_pos 3 3 (by norm_num), approx_pos 3 2 (by norm_num),
      approx_pos 3 1 (by norm_num), approx_zero 3]
    ring
  · simp [haarWaveletTransform, approx_pos 3 2 (by norm_num), approx_pos 3 1 (by norm_num),
      detail_apply 3, approx_zero 3, l1]
    ring
  · simp [haarWaveletTransform, approx_pos 3 1 (by norm_num), detail_apply 3, approx_zero 3, l2]
    linear_combination (-4 : ℝ) * inv_sqrt_two_sq
  · simp [haarWaveletTransform, approx_pos 3 1 (by norm_num), detail_apply 3, approx_zero 3, l3]
    linear_combination (-4 : ℝ) * inv_sqrt_two_sq
  · simp [haarWaveletTransform, detail_apply 3, approx_zero 3, l4]
    ring
  · simp [haarWaveletTransform, detail_apply 3, approx_zero 3, l5]
    ring
  · simp [haarWaveletTransform, detail_apply 3, approx_zero 3, l6]
    ring
  · simp [haarWaveletTransform, detail_apply 3, approx_zero 3, l7]
    ring

/-- `36 s^3 = 9√2` and `-16 s^3 = -4√2` for `s = 1/√2`. -/
example : 36 * (Real.sqrt 2)⁻¹ ^ 3 = 9 * Real.sqrt 2 ∧ -16 * (Real.sqrt 2)⁻¹ ^ 3 = -4 * Real.sqrt 2 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  constructor
  · field_simp
    linear_combination (-9) * (Real.sqrt 2 * Real.sqrt 2 + 2) * h
  · field_simp
    linear_combination 4 * (Real.sqrt 2 * Real.sqrt 2 + 2) * h

end Catalogue.Tests.HaarWaveletTransform
