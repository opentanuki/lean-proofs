import Catalogue.Maps.DiscreteFourierTransformOfLength4
import Catalogue.Maps.DiscreteFourierTransformOfLength5
import Catalogue.Maps.DiscreteFourierTransformOfLength7
import Catalogue.Maps.DiscreteFourierTransformOfLength8
import Catalogue.Maps.DiscreteFourierTransformOfLength9
import Catalogue.Maps.DiscreteFourierTransformOfLength16
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Checks of the definitions of M001255, M001256, M001257, M001258, M001259, and M001260 against
the records, with values computed outside Lean from the records' formulas: the full matrix
`((-i)^{jk})` of length 4, the transforms of `e_2` and `e_4` of length 8 and of `e_4` and `e_8` of
length 16, where `ω^2 = -i` and `ω^4 = -i` respectively, the value `e^{-2πi/8} = (1 - i)/√2`, the
real part `(√5 - 1)/4` of `e^{-2πi/5}`, the transform `(n, 0, …, 0)` of `∑ j, e_j` for
`n = 5, 7, 9`, the imaginary part `-sin(2π/n) < 0` of the coordinate `x̂_1 = ω` of the transform
of `e_1` for `n = 5, 7, 9`, which fixes the sign of the exponent of `ω = e^{-2πi/n}`, and the
reduction of the exponent `jk` modulo `7` and `9`. -/

namespace Catalogue.Tests.DiscreteFourierTransformsOfSmallLength

open Catalogue OpenTanuki Module Complex

/-- The transform of `e_m` has the coordinates `ω^{mk}`. -/
theorem dft_basis (n : ℕ) (ω : ℂ) (hω : IsPrincipalRoot ω n) (m k : Fin n) :
    discreteFourierTransform n ℂ ω hω (CyclicGroupAlgebras.basis n ℂ m) k = ω ^ ((m : ℕ) * k) := by
  simp [discreteFourierTransform, Matrix.mulVec, dotProduct, Finsupp.single_apply]

/-- The transform of `∑ j, e_j` is `(n, 0, …, 0)`. -/
theorem dft_ones (n : ℕ) (ω : ℂ) (hω : IsPrincipalRoot ω n) (k : Fin n) :
    discreteFourierTransform n ℂ ω hω (∑ j, CyclicGroupAlgebras.basis n ℂ j) k =
      if (k : ℕ) = 0 then (n : ℂ) else 0 := by
  simp only [map_sum, Finset.sum_apply, dft_basis]
  split_ifs with hk
  · simp [hk]
  · rw [Fin.sum_univ_eq_sum_range (fun j => ω ^ (j * (k : ℕ)))]
    exact hω.2 k (Nat.pos_of_ne_zero hk) k.isLt

/-- `(-i)^m = (-i)^{m mod 4}`. -/
theorem neg_I_pow (m : ℕ) : (-I) ^ m = (-I) ^ (m % 4) := by
  have h4 : (-I) ^ 4 = 1 := by norm_num [pow_succ, I_mul_I]
  conv_lhs => rw [← Nat.mod_add_div m 4, pow_add, pow_mul, h4, one_pow, mul_one]

/-! Length 4: the matrix `((-i)^{jk})_{k, j}`. -/

example (m k : Fin 4) : discreteFourierTransformOfLength4 (CyclicGroupAlgebras.basis 4 ℂ m) k =
    !![1, 1, 1, 1; 1, -I, -1, I; 1, -1, 1, -1; 1, I, -1, -I] k m := by
  rw [discreteFourierTransformOfLength4, dft_basis, neg_I_pow]
  fin_cases m <;> fin_cases k <;> simp [pow_succ, I_mul_I]

/-! Lengths 8 and 16. -/

/-- `e^{-πi/2} = -i`. -/
theorem exp_neg_quarter : exp (-(Real.pi / 2 : ℝ) * I) = -I := by
  rw [neg_mul, exp_neg, ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I, inv_I]

/-- `(e^{-2πi/8})^2 = -i`. -/
theorem omega8_sq : exp (-2 * Real.pi * I / 8) ^ 2 = -I := by
  rw [← exp_nat_mul, ← exp_neg_quarter]
  congr 1
  push_cast
  ring

/-- `(e^{-2πi/16})^4 = -i`. -/
theorem omega16_pow_four : exp (-2 * Real.pi * I / 16) ^ 4 = -I := by
  rw [← exp_nat_mul, ← exp_neg_quarter]
  congr 1
  push_cast
  ring

/-- `e^{-2πi/8} = (√2/2)(1 - i)`. -/
example : exp (-2 * Real.pi * I / 8) = ⟨Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)⟩ := by
  have h : -2 * (Real.pi : ℂ) * I / 8 = ((-(Real.pi / 4)) : ℝ) * I := by
    push_cast
    ring
  rw [h]
  apply Complex.ext
  · rw [exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_four]
  · rw [exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_four]

example (k : Fin 8) : discreteFourierTransformOfLength8 (CyclicGroupAlgebras.basis 8 ℂ 2) k =
    ![1, -I, -1, I, 1, -I, -1, I] k := by
  rw [discreteFourierTransformOfLength8, dft_basis, show ((2 : Fin 8) : ℕ) = 2 from rfl, pow_mul,
    omega8_sq, neg_I_pow]
  fin_cases k <;> simp [pow_succ, I_mul_I]

example (k : Fin 8) : discreteFourierTransformOfLength8 (CyclicGroupAlgebras.basis 8 ℂ 4) k =
    ![1, -1, 1, -1, 1, -1, 1, -1] k := by
  rw [discreteFourierTransformOfLength8, dft_basis,
    show ((4 : Fin 8) : ℕ) * (k : ℕ) = 2 * (2 * (k : ℕ)) by rw [show ((4 : Fin 8) : ℕ) = 4 from rfl]; ring,
    pow_mul, omega8_sq, neg_I_pow]
  fin_cases k <;> simp [pow_succ, I_mul_I]

example (k : Fin 16) : discreteFourierTransformOfLength16 (CyclicGroupAlgebras.basis 16 ℂ 4) k =
    ![1, -I, -1, I, 1, -I, -1, I, 1, -I, -1, I, 1, -I, -1, I] k := by
  rw [discreteFourierTransformOfLength16, dft_basis, show ((4 : Fin 16) : ℕ) = 4 from rfl, pow_mul,
    omega16_pow_four, neg_I_pow]
  fin_cases k <;> simp [pow_succ, I_mul_I]

example (k : Fin 16) : discreteFourierTransformOfLength16 (CyclicGroupAlgebras.basis 16 ℂ 8) k =
    ![1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1] k := by
  rw [discreteFourierTransformOfLength16, dft_basis,
    show ((8 : Fin 16) : ℕ) * (k : ℕ) = 4 * (2 * (k : ℕ)) by rw [show ((8 : Fin 16) : ℕ) = 8 from rfl]; ring,
    pow_mul, omega16_pow_four, neg_I_pow]
  fin_cases k <;> simp [pow_succ, I_mul_I]

/-! Lengths 5, 7, and 9. -/

/-- The real part of `e^{-2πi/5}` is `cos(2π/5) = (√5 - 1)/4`. -/
example : (exp (-2 * Real.pi * I / 5)).re = (Real.sqrt 5 - 1) / 4 := by
  have h : -2 * (Real.pi : ℂ) * I / 5 = ((-(2 * (Real.pi / 5))) : ℝ) * I := by
    push_cast
    ring
  rw [h, exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_two_mul, Real.cos_pi_div_five]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

example (k : Fin 5) : discreteFourierTransformOfLength5 (∑ j, CyclicGroupAlgebras.basis 5 ℂ j) k =
    ![5, 0, 0, 0, 0] k := by
  rw [discreteFourierTransformOfLength5, dft_ones]
  fin_cases k <;> simp

example (k : Fin 7) : discreteFourierTransformOfLength7 (∑ j, CyclicGroupAlgebras.basis 7 ℂ j) k =
    ![7, 0, 0, 0, 0, 0, 0] k := by
  rw [discreteFourierTransformOfLength7, dft_ones]
  fin_cases k <;> simp

example (k : Fin 9) : discreteFourierTransformOfLength9 (∑ j, CyclicGroupAlgebras.basis 9 ℂ j) k =
    ![9, 0, 0, 0, 0, 0, 0, 0, 0] k := by
  rw [discreteFourierTransformOfLength9, dft_ones]
  fin_cases k <;> simp

/-- The coordinate `k = 4` of the transform of `e_3` of length 9 is `ω^{12} = ω^3`. -/
example : discreteFourierTransformOfLength9 (CyclicGroupAlgebras.basis 9 ℂ 3) 4 =
    exp (-2 * Real.pi * I / 9) ^ 3 := by
  rw [discreteFourierTransformOfLength9, dft_basis,
    show ((3 : Fin 9) : ℕ) * ((4 : Fin 9) : ℕ) = 9 + 3 from rfl, pow_add,
    isPrincipalRoot_exp_neg_9.1, one_mul]

/-! The sign of the exponent: `x̂_1 = ω` for `x = e_1`, whose imaginary part is `-sin(2π/n) < 0`. -/

/-- The imaginary part of `e^{-2πi/n}` is `-sin(2π/n)`, which is negative for `n ≥ 3`. -/
theorem im_omega (n : ℕ) (hn : 3 ≤ n) :
    (exp (-2 * Real.pi * I / n)).im = -Real.sin (2 * Real.pi / n) ∧
      -Real.sin (2 * Real.pi / n) < 0 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h : -2 * (Real.pi : ℂ) * I / n = ((-(2 * Real.pi / n)) : ℝ) * I := by
    push_cast
    ring
  refine ⟨by rw [h, exp_ofReal_mul_I_im, Real.sin_neg], neg_neg_of_pos ?_⟩
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]

example : (discreteFourierTransformOfLength5 (CyclicGroupAlgebras.basis 5 ℂ 1) 1).im =
    -Real.sin (2 * Real.pi / 5) ∧
      (discreteFourierTransformOfLength5 (CyclicGroupAlgebras.basis 5 ℂ 1) 1).im < 0 := by
  obtain ⟨h1, h2⟩ := im_omega 5 (by norm_num)
  simp only [Nat.cast_ofNat] at h1 h2
  rw [discreteFourierTransformOfLength5, dft_basis,
    show ((1 : Fin 5) : ℕ) * ((1 : Fin 5) : ℕ) = 1 from rfl, pow_one]
  exact ⟨h1, by rw [h1]; exact h2⟩

example : (discreteFourierTransformOfLength7 (CyclicGroupAlgebras.basis 7 ℂ 1) 1).im =
    -Real.sin (2 * Real.pi / 7) ∧
      (discreteFourierTransformOfLength7 (CyclicGroupAlgebras.basis 7 ℂ 1) 1).im < 0 := by
  obtain ⟨h1, h2⟩ := im_omega 7 (by norm_num)
  simp only [Nat.cast_ofNat] at h1 h2
  rw [discreteFourierTransformOfLength7, dft_basis,
    show ((1 : Fin 7) : ℕ) * ((1 : Fin 7) : ℕ) = 1 from rfl, pow_one]
  exact ⟨h1, by rw [h1]; exact h2⟩

example : (discreteFourierTransformOfLength9 (CyclicGroupAlgebras.basis 9 ℂ 1) 1).im =
    -Real.sin (2 * Real.pi / 9) ∧
      (discreteFourierTransformOfLength9 (CyclicGroupAlgebras.basis 9 ℂ 1) 1).im < 0 := by
  obtain ⟨h1, h2⟩ := im_omega 9 (by norm_num)
  simp only [Nat.cast_ofNat] at h1 h2
  rw [discreteFourierTransformOfLength9, dft_basis,
    show ((1 : Fin 9) : ℕ) * ((1 : Fin 9) : ℕ) = 1 from rfl, pow_one]
  exact ⟨h1, by rw [h1]; exact h2⟩

/-- The coordinate `k = 4` of the transform of `e_3` of length 7 is `ω^{12} = ω^5`. -/
example : discreteFourierTransformOfLength7 (CyclicGroupAlgebras.basis 7 ℂ 3) 4 =
    exp (-2 * Real.pi * I / 7) ^ 5 := by
  rw [discreteFourierTransformOfLength7, dft_basis,
    show ((3 : Fin 7) : ℕ) * ((4 : Fin 7) : ℕ) = 7 + 5 from rfl, pow_add,
    isPrincipalRoot_exp_neg_7.1, one_mul]

end Catalogue.Tests.DiscreteFourierTransformsOfSmallLength
