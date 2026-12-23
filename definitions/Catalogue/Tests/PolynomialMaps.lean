import Catalogue.Maps.PolynomialMultiplication
import Catalogue.Maps.ElementarySymmetricPolynomials
import Catalogue.Maps.Monomial
import Catalogue.Maps.PolynomialEvaluation
import Catalogue.Maps.FixedPolynomialEvaluation
import Catalogue.Maps.PolynomialDivisionWithRemainder
import Catalogue.Maps.MultivariatePolynomialMultiplication
import Catalogue.Maps.PolynomialInterpolation

/-! Checks of the polynomial maps against the records M000020 (Polynomial multiplication), M001450
(Polynomial evaluation), M001451 (Evaluation of a fixed polynomial), M001452 (Polynomial division
with remainder), M001453 (Polynomial interpolation), M001463 (Multivariate polynomial
multiplication), M001465 (Elementary symmetric polynomials), and M001470 (Monomial), with values
computed outside Lean from the records' formulas: `(1 + 2x + 3x^2)(4 + 5x) = 4 + 13x + 22x^2 +
15x^3`; the product of `1 + 2x_2 - x_1 + 3x_1x_2` and `2 - x_2 + x_1 + x_1x_2`, whose coefficients
in the lexicographic order of the exponent vectors are `(2, 3, -2, -1, 10, -1, -1, 2, 3)`; the
product of the same `1 + 2x_2 - x_1 + 3x_1x_2` and
`(2 - x_2 + x_2^2) + (3x_2 - 2x_2^2)x_1 + (1 + x_2 - x_2^2)x_1^2`, with coefficients
`(2, 3, -1, 2, -2, 10, 0, -1, 1, 0, 12, -8, -1, 2, 4, -3)`;
`e_{3,k}(1, 2, 3) = 6, 11, 6`; `2^2 · 3 = 12`; `1 + 2·2 + 3·2^2 + 4·2^3 = 49`;
`3 + 2·5 + 5^2 = 38`; the division of `1 + 2t + 3t^2 + 4t^3` by `t^2 + t + 2` with quotient
`-1 + 4t` and remainder `3 - 5t`; and Lagrange's interpolation through two nodes, with
`c_1 = (y_1 - y_2)/(x_1 - x_2)` and `c_0 = (x_1y_2 - x_2y_1)/(x_1 - x_2)`, and through three nodes,
with the coefficients given below. -/

namespace Catalogue.Tests.PolynomialMaps

open Catalogue OpenTanuki MvPolynomial

example : polynomialMultiplication 3 2 ℤ ![1, 2, 3] ![4, 5] = ![4, 13, 22, 15] := by
  funext k
  fin_cases k <;> rfl

example : multivariatePolynomialMultiplication 2 2 2 ℤ ![1, 2, -1, 3] ![2, -1, 1, 1] =
    ![2, 3, -2, -1, 10, -1, -1, 2, 3] := by
  funext k
  fin_cases k <;> decide

example : multivariatePolynomialMultiplication 2 2 3 ℤ ![1, 2, -1, 3]
    ![2, -1, 1, 0, 3, -2, 1, 1, -1] =
    ![2, 3, -1, 2, -2, 10, 0, -1, 1, 0, 12, -8, -1, 2, 4, -3] := by
  funext k
  fin_cases k <;> decide

example : (fun k => aeval ![(1 : ℤ), 2, 3] (elementarySymmetricPolynomials 3 ℤ k)) =
    ![6, 11, 6] := by
  funext k
  fin_cases k <;>
    simp only [elementarySymmetricPolynomials, aeval_esymm_eq_multiset_esymm] <;> decide

example : aeval ![(2 : ℤ), 3] (monomial 2 ![2, 1] ℤ 0) = 12 := by
  simp [monomial, Fin.prod_univ_two]

example : aeval ![(1 : ℤ), 2, 3, 4, 2] (polynomialEvaluation 3 ℤ 0) = 49 := by
  simp [polynomialEvaluation, Fin.sum_univ_four]

/-- The polynomial `3 + 2t + t^2`, of degree `2`. -/
noncomputable abbrev f : Polynomial ℤ := 3 + 2 * Polynomial.X + Polynomial.X ^ 2

theorem f_deg : f.degree = (2 : ℕ) := by
  unfold f
  compute_degree!

example : aeval ![(5 : ℤ)] (fixedPolynomialEvaluation 2 ℤ f f_deg 0) = 38 := by
  simp [fixedPolynomialEvaluation, Finset.sum_range_succ, Polynomial.coeff_X,
    Polynomial.coeff_X_pow]

/-! Division with remainder for `m = n = 2`, as polynomials: with `a = a_0 + a_1t + a_2t^2 + a_3t^3`
and `b = t^2 + b_1t + b_0`, the recurrence of the record gives `q_1 = a_3`, `q_0 = a_2 - b_1a_3`,
`r_0 = a_0 - b_0a_2 + b_0b_1a_3`, and `r_1 = a_1 - b_0a_3 - b_1a_2 + b_1^2a_3`. -/

section Division

theorem division_formula : polynomialDivisionWithRemainder 2 2 ℚ =
    ![X 2 - X 5 * X 3, X 3, X 0 - X 4 * X 2 + X 4 * X 5 * X 3,
      X 1 - X 4 * X 3 - X 5 * X 2 + X 5 ^ 2 * X 3] := by
  funext k
  simp only [polynomialDivisionWithRemainder]
  set a : Polynomial (MvPolynomial (Fin (2 + 2 + 2)) ℚ) :=
    ∑ i : Fin (2 + 2), Polynomial.monomial i (X (Fin.castAdd 2 i)) with ha'
  set b : Polynomial (MvPolynomial (Fin (2 + 2 + 2)) ℚ) := Polynomial.X ^ 2 +
    ∑ l : Fin 2, Polynomial.monomial l (X (Fin.natAdd (2 + 2) l)) with hb'
  have ha : a = Polynomial.C (X 0) + Polynomial.C (X 1) * Polynomial.X +
      Polynomial.C (X 2) * Polynomial.X ^ 2 + Polynomial.C (X 3) * Polynomial.X ^ 3 := by
    rw [ha']
    show ∑ i : Fin 4, Polynomial.monomial (i : ℕ) (X (Fin.castAdd 2 i)) = _
    simp only [Fin.sum_univ_four, ← Polynomial.C_mul_X_pow_eq_monomial,
      show (Fin.castAdd 2 (0 : Fin 4) : Fin (2 + 2 + 2)) = 0 from rfl,
      show (Fin.castAdd 2 (1 : Fin 4) : Fin (2 + 2 + 2)) = 1 from rfl,
      show (Fin.castAdd 2 (2 : Fin 4) : Fin (2 + 2 + 2)) = 2 from rfl,
      show (Fin.castAdd 2 (3 : Fin 4) : Fin (2 + 2 + 2)) = 3 from rfl,
      show ((0 : Fin 4) : ℕ) = 0 from rfl, show ((1 : Fin 4) : ℕ) = 1 from rfl,
      show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl, pow_zero,
      pow_one, mul_one]
  have hb : b = Polynomial.X ^ 2 + Polynomial.C (X 5) * Polynomial.X + Polynomial.C (X 4) := by
    simp only [hb', Fin.sum_univ_two, ← Polynomial.C_mul_X_pow_eq_monomial]
    rw [show (Fin.natAdd (2 + 2) (0 : Fin 2) : Fin (2 + 2 + 2)) = 4 from rfl,
      show (Fin.natAdd (2 + 2) (1 : Fin 2) : Fin (2 + 2 + 2)) = 5 from rfl]
    simp only [Fin.val_zero, Fin.val_one]
    ring
  have hmonic : b.Monic := by
    have h2 : (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin (2 + 2 + 2)) ℚ)).degree = 2 :=
      Polynomial.degree_X_pow 2
    have h1 : (Polynomial.X ^ 2 + Polynomial.C (X 5) * Polynomial.X :
        Polynomial (MvPolynomial (Fin (2 + 2 + 2)) ℚ)).degree = 2 := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt, h2]
      exact (Polynomial.degree_C_mul_X_le _).trans_lt (by rw [h2]; norm_num)
    rw [hb]
    refine ((Polynomial.monic_X_pow 2).add_of_left ?_).add_of_left ?_
    · exact (Polynomial.degree_C_mul_X_le _).trans_lt (by rw [h2]; norm_num)
    · exact Polynomial.degree_C_le.trans_lt (by rw [h1]; norm_num)
  obtain ⟨hq, hr⟩ := Polynomial.div_modByMonic_unique (f := a)
    (Polynomial.C (X 2 - X 5 * X 3) + Polynomial.C (X 3) * Polynomial.X)
    (Polynomial.C (X 0 - X 4 * X 2 + X 4 * X 5 * X 3) +
      Polynomial.C (X 1 - X 4 * X 3 - X 5 * X 2 + X 5 ^ 2 * X 3) * Polynomial.X) hmonic
    ⟨by rw [ha, hb]; simp only [map_sub, map_add, map_mul, map_pow]; ring, by
      have hdb : b.natDegree = 2 := by rw [hb]; compute_degree!
      refine Polynomial.degree_lt_degree (lt_of_le_of_lt (b := 1) ?_ (by rw [hdb]; norm_num))
      compute_degree⟩
  rw [hq, hr]
  have hc : ∀ c : MvPolynomial (Fin (2 + 2 + 2)) ℚ, (Polynomial.C c ^ 2).coeff 0 = c ^ 2 :=
    fun c => by rw [← Polynomial.C_pow, Polynomial.coeff_C_zero]
  fin_cases k <;> simp [Polynomial.coeff_X, Polynomial.coeff_C, hc]

/-- The division of `1 + 2t + 3t^2 + 4t^3` by `t^2 + t + 2`: quotient `-1 + 4t`, remainder
`3 - 5t`. -/
example : (fun k => eval ![(1 : ℚ), 2, 3, 4, 2, 1] (polynomialDivisionWithRemainder 2 2 ℚ k)) =
    ![-1, 4, 3, -5] := by
  rw [division_formula]
  funext k
  fin_cases k <;> simp <;> norm_num

end Division

/-! Interpolation through two nodes. -/

section Interpolation

open StraightLine.Division

theorem vars_sub_ne_zero : vars (2 + 2) ℚ 0 - vars (2 + 2) ℚ 1 ≠ 0 := by
  unfold StraightLine.Division.vars
  rw [← map_sub]
  exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin (2 + 2)) ℚ)
    (RatFun (2 + 2) ℚ))).mpr (sub_ne_zero.mpr (X_injective.ne (by decide)))

example : polynomialInterpolation 2 ℚ 1 =
      (vars (2 + 2) ℚ 2 - vars (2 + 2) ℚ 3) / (vars (2 + 2) ℚ 0 - vars (2 + 2) ℚ 1) ∧
    polynomialInterpolation 2 ℚ 0 =
      (vars (2 + 2) ℚ 0 * vars (2 + 2) ℚ 3 - vars (2 + 2) ℚ 1 * vars (2 + 2) ℚ 2) /
        (vars (2 + 2) ℚ 0 - vars (2 + 2) ℚ 1) := by
  have h := vars_sub_ne_zero
  have h' : vars (2 + 2) ℚ 1 - vars (2 + 2) ℚ 0 ≠ 0 := by
    rw [← neg_sub]
    exact neg_ne_zero.mpr h
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  simp only [polynomialInterpolation, Fin.sum_univ_two, he0, he1, Finset.prod_singleton]
  constructor
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X]
    field_simp
    ring
  · simp [Polynomial.coeff_X, Polynomial.coeff_C]
    field_simp
    ring

/-- The nodes and values for `n = 3`. -/
noncomputable abbrev x₃ (i : Fin 3) : RatFun (3 + 3) ℚ := vars (3 + 3) ℚ (Fin.castAdd 3 i)

noncomputable abbrev y₃ (i : Fin 3) : RatFun (3 + 3) ℚ := vars (3 + 3) ℚ (Fin.natAdd 3 i)

theorem quad {K : Type*} [Field K] (y p q s t : K) :
    Polynomial.C y * ((Polynomial.C p * (Polynomial.X - Polynomial.C s)) *
      (Polynomial.C q * (Polynomial.X - Polynomial.C t))) =
    Polynomial.C (y * p * q) * Polynomial.X ^ 2 + Polynomial.C (-(y * p * q * (s + t))) *
      Polynomial.X + Polynomial.C (y * p * q * s * t) := by
  simp only [map_mul, map_neg, map_add]
  ring

/-- With `j` and `k` the other two indices, `c_2 = ∑ y_i (x_i - x_j)⁻¹(x_i - x_k)⁻¹`,
`c_1 = -∑ y_i(x_j + x_k)(x_i - x_j)⁻¹(x_i - x_k)⁻¹`, and
`c_0 = ∑ y_ix_jx_k(x_i - x_j)⁻¹(x_i - x_k)⁻¹`. -/
example : polynomialInterpolation 3 ℚ 2 =
      y₃ 0 * (x₃ 0 - x₃ 1)⁻¹ * (x₃ 0 - x₃ 2)⁻¹ + y₃ 1 * (x₃ 1 - x₃ 0)⁻¹ * (x₃ 1 - x₃ 2)⁻¹ +
        y₃ 2 * (x₃ 2 - x₃ 0)⁻¹ * (x₃ 2 - x₃ 1)⁻¹ ∧
    polynomialInterpolation 3 ℚ 1 =
      -(y₃ 0 * (x₃ 1 + x₃ 2) * (x₃ 0 - x₃ 1)⁻¹ * (x₃ 0 - x₃ 2)⁻¹) -
        y₃ 1 * (x₃ 0 + x₃ 2) * (x₃ 1 - x₃ 0)⁻¹ * (x₃ 1 - x₃ 2)⁻¹ -
        y₃ 2 * (x₃ 0 + x₃ 1) * (x₃ 2 - x₃ 0)⁻¹ * (x₃ 2 - x₃ 1)⁻¹ ∧
    polynomialInterpolation 3 ℚ 0 =
      y₃ 0 * x₃ 1 * x₃ 2 * (x₃ 0 - x₃ 1)⁻¹ * (x₃ 0 - x₃ 2)⁻¹ +
        y₃ 1 * x₃ 0 * x₃ 2 * (x₃ 1 - x₃ 0)⁻¹ * (x₃ 1 - x₃ 2)⁻¹ +
        y₃ 2 * x₃ 0 * x₃ 1 * (x₃ 2 - x₃ 0)⁻¹ * (x₃ 2 - x₃ 1)⁻¹ := by
  have he0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have he2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  simp only [polynomialInterpolation, Fin.sum_univ_three, he0, he1, he2,
    Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
    Finset.prod_singleton, quad, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [x₃, y₃] <;> ring

end Interpolation

end Catalogue.Tests.PolynomialMaps
