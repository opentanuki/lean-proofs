import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt

/-! Lemmas that the generated proofs of circuits with algebraic constants use to write the real
values of the constants, and the coefficients of the catalogue's maps, as polynomials in one
cosine.

* An angle `y` that differs from `x` or `-x` by an integer multiple `n π` has the cosine
  `(-1)^n cos x` (`cos_reduce`, `cos_reduce_neg`), and the sine of `y` is the cosine of
  `π/2 - y`, reduced in the same way (`sin_reduce`, `sin_reduce_neg`). Every cosine and sine of
  a rational multiple of `π` is therefore `± cos(a π/N)` for some `0 ≤ a ≤ N/2`.
* The cosines of the multiples of `θ` satisfy the three-term recurrence
  `cos(x + 2θ) = 2 cos θ cos(x + θ) - cos x` (`cos_three_term`), so that `cos(a θ)` is the
  Chebyshev polynomial `T_a` evaluated at `cos θ`. For `θ := π/N` with `N` even,
  `cos((N/2) θ) = cos(π/2) = 0` (`cos_eq_zero_of_eq_pi_div_two`) is the polynomial relation of
  `cos θ`, and `cos θ` is positive (`cos_pi_div_ne_zero`).
* The reciprocal of `√2` satisfies `2 (√2)⁻¹^2 = 1` (`inv_sqrt_two_relation`) and equals
  `cos(π/4)` (`inv_sqrt_two_eq_cos`), `√2/2` satisfies the same relation
  (`sqrt_two_div_two_relation`), and `√3/2` satisfies `4 (√3/2)^2 = 3`
  (`sqrt_three_div_two_relation`). -/

namespace Circuits.Algebraic

/-- Let `θ`, `x`, `y`, and `z` be real numbers with `y = x + θ` and `z = x + 2θ`. Then
`cos z = 2 cos θ cos y - cos x`. -/
theorem cos_three_term {θ x y z : ℝ} (hy : y = x + θ) (hz : z = x + 2 * θ) :
    Real.cos z = 2 * Real.cos θ * Real.cos y - Real.cos x := by
  have h1 : z = y + θ := by rw [hz, hy]; ring
  have h2 : x = y - θ := by rw [hy]; ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  ring

/-- Let `x` and `y` be real numbers and `n` an integer with `y = x + n π`. Then
`cos y = (-1)^n cos x`. -/
theorem cos_reduce {x y : ℝ} (n : ℤ) (h : y = x + n * Real.pi) :
    Real.cos y = (-1) ^ n * Real.cos x := by
  rw [h, Real.cos_add_int_mul_pi]

/-- Let `x` and `y` be real numbers and `n` an integer with `y = -x + n π`. Then
`cos y = (-1)^n cos x`. -/
theorem cos_reduce_neg {x y : ℝ} (n : ℤ) (h : y = -x + n * Real.pi) :
    Real.cos y = (-1) ^ n * Real.cos x := by
  rw [h, Real.cos_add_int_mul_pi, Real.cos_neg]

/-- Let `x` and `y` be real numbers and `n` an integer with `π/2 - y = x + n π`. Then
`sin y = (-1)^n cos x`. -/
theorem sin_reduce {x y : ℝ} (n : ℤ) (h : Real.pi / 2 - y = x + n * Real.pi) :
    Real.sin y = (-1) ^ n * Real.cos x := by
  rw [← Real.cos_pi_div_two_sub, h, Real.cos_add_int_mul_pi]

/-- Let `x` and `y` be real numbers and `n` an integer with `π/2 - y = -x + n π`. Then
`sin y = (-1)^n cos x`. -/
theorem sin_reduce_neg {x y : ℝ} (n : ℤ) (h : Real.pi / 2 - y = -x + n * Real.pi) :
    Real.sin y = (-1) ^ n * Real.cos x := by
  rw [← Real.cos_pi_div_two_sub, h, Real.cos_add_int_mul_pi, Real.cos_neg]

/-- Let `y` be a real number with `y = π/2`. Then `cos y = 0`. -/
theorem cos_eq_zero_of_eq_pi_div_two {y : ℝ} (h : y = Real.pi / 2) : Real.cos y = 0 := by
  rw [h, Real.cos_pi_div_two]

/-- Let `N` be a natural number with `2 < N`. Then `cos(π/N)` is nonzero. -/
theorem cos_pi_div_ne_zero {N : ℕ} (hN : 2 < N) : Real.cos (Real.pi / N) ≠ 0 := by
  have hN' : (2 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 < Real.pi / N := div_pos Real.pi_pos (by linarith)
  have hlt : Real.pi / N < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) hN'
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩).ne'

/-- The reciprocal of `√2` satisfies `2 (√2)⁻¹^2 = 1`. -/
theorem inv_sqrt_two_relation : 2 * (Real.sqrt 2)⁻¹ ^ 2 = 1 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The number `√2/2` satisfies `2 (√2/2)^2 = 1`. -/
theorem sqrt_two_div_two_relation : 2 * (Real.sqrt 2 / 2) ^ 2 = 1 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The number `√3/2` satisfies `4 (√3/2)^2 = 3`. -/
theorem sqrt_three_div_two_relation : 4 * (Real.sqrt 3 / 2) ^ 2 = 3 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The reciprocal of `√2` is `cos(π/4)`. -/
theorem inv_sqrt_two_eq_cos : (Real.sqrt 2)⁻¹ = Real.cos (Real.pi / 4) := by
  have h : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [Real.cos_pi_div_four, inv_eq_iff_eq_inv, inv_div, eq_div_iff h]
  exact h2

end Circuits.Algebraic
