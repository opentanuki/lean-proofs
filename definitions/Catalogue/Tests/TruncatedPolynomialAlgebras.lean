import Catalogue.TruncatedPolynomialAlgebras

/-! Checks of the truncated polynomial algebra definitions against the records O000110,
M000310, M000661, M000662, M001458, M001459, M001460, M001461, and M001462, with `n = 4` over
`ℚ`. The values were computed outside Lean from the records' formulas: the products
`w_k = ∑ i ≤ k, u_i v_{k-i}`, the inverse recurrence `v_0 = u_0⁻¹`,
`v_k = -u_0⁻¹ ∑ 1 ≤ i ≤ k, u_i v_{k-i}` in closed form, and the finite series of the power series
maps at `f - 1 = g = x + 2x^2 + 3x^3`, which agree with the Taylor series of `exp`, `log`, `√`,
and `(1 + t)^(3/2)` at `t + 2t^2 + 3t^3`. -/

namespace Catalogue.Tests.TruncatedPolynomialAlgebras

open Catalogue OpenTanuki MvPolynomial Module Finset

noncomputable abbrev b : Basis (Fin 4) ℚ (TruncatedPolynomialAlgebras 4 ℚ) :=
  TruncatedPolynomialAlgebras.basis 4 ℚ

/-- The class `x` of the variable. -/
noncomputable abbrev x : TruncatedPolynomialAlgebras 4 ℚ := AdjoinRoot.root _

theorem x_four : x ^ 4 = 0 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 4 : Polynomial ℚ)
  simpa only [Polynomial.eval₂_X_pow] using h

theorem basis_apply (i : Fin 4) : b i = x ^ (i : ℕ) :=
  monicQuotientBasis_apply _ _ _ _ i

theorem b0 : b 0 = 1 := by rw [basis_apply, Fin.val_zero, pow_zero]

theorem b1 : b 1 = x := by rw [basis_apply, Fin.val_one, pow_one]

theorem b2 : b 2 = x ^ 2 := by rw [basis_apply, Fin.val_two]

theorem b3 : b 3 = x ^ 3 := by rw [basis_apply]; rfl

/-- The element with integer coordinates `c₀, …, c₃` is `c₀ + c₁x + c₂x^2 + c₃x^3`. -/
theorem elem (c₀ c₁ c₂ c₃ : ℤ) :
    b.equivFun.symm ![(c₀ : ℚ), c₁, c₂, c₃] =
      (c₀ : AdjoinRoot (Polynomial.X ^ 4 : Polynomial ℚ)) + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 := by
  simp [Basis.equivFun_symm_apply, Fin.sum_univ_four, b0, b1, b2, b3, Algebra.smul_def]

theorem repr_elem (c : Fin 4 → ℚ) : b.repr (b.equivFun.symm c) = c := by
  funext i
  rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-! Products of basis elements: `x^i x^j = x^(i+j)` for `i + j < 4` and `0` otherwise. -/

example : b 1 * b 2 = b 3 := by
  rw [b1, b2, b3]
  ring

example : b 1 * b 3 = 0 := by
  rw [b1, b3]
  linear_combination x_four

example : b 2 * b 2 = 0 := by
  rw [b2]
  linear_combination x_four

example : b 2 * b 3 = 0 := by
  rw [b2, b3]
  linear_combination x * x_four

example : b 3 * b 3 = 0 := by
  rw [b3]
  linear_combination x ^ 2 * x_four

/-! Multiplication: `(1 + 2x - x^2 + 3x^3)(2 - x + x^2 + x^3) = 2 + 3x - 3x^2 + 10x^3`. -/

example : truncatedPolynomialMultiplication 4 ℚ (b.equivFun.symm ![1, 2, -1, 3])
    (b.equivFun.symm ![2, -1, 1, 1]) = b.equivFun.symm ![2, 3, -3, 10] := by
  have h := elem 1 2 (-1) 3
  have h' := elem 2 (-1) 1 1
  have h'' := elem 2 3 (-3) 10
  push_cast at h h' h''
  rw [truncatedPolynomialMultiplication, LinearMap.mul_apply', h, h', h'']
  linear_combination (3 * x ^ 2 + 2 * x - 2) * x_four

/-! Squaring: the coordinates of the square of `1 + 2x - x^2 + 3x^3` are `(1, 4, 2, 2)`. -/

example : (fun k => eval ![1, 2, -1, 3] (truncatedPolynomialSquaring 4 ℚ k)) = ![1, 4, 2, 2] := by
  have hsq : b.equivFun.symm ![1, 2, -1, 3] * b.equivFun.symm ![1, 2, -1, 3] =
      b.equivFun.symm ![1, 4, 2, 2] := by
    have h := elem 1 2 (-1) 3
    have h' := elem 1 4 2 2
    push_cast at h h'
    rw [h, h']
    linear_combination (9 * x ^ 2 - 6 * x + 13) * x_four
  funext k
  have e := eval_diagonalPolynomial b b (LinearMap.mul ℚ (TruncatedPolynomialAlgebras 4 ℚ))
    (b.equivFun.symm ![1, 2, -1, 3]) k
  rw [repr_elem, LinearMap.mul_apply', hsq, repr_elem] at e
  exact e

/-! The inverse: the recurrence gives `v_0 = 1/u_0`, `v_1 = -u_1/u_0^2`,
`v_2 = (u_1^2 - u_0u_2)/u_0^3`, and `v_3 = -(u_0^2u_3 - 2u_0u_1u_2 + u_1^3)/u_0^4`. -/

section Inverse

open StraightLine.Division

theorem vars_ne_zero (i : Fin 4) : vars 4 ℚ i ≠ 0 := by
  unfold StraightLine.Division.vars
  exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 4) ℚ) (RatFun 4 ℚ))).mpr
    (X_ne_zero i)

theorem inv0 : truncatedPolynomialInverse 4 ℚ 0 = (vars 4 ℚ 0)⁻¹ := by
  rw [truncatedPolynomialInverse]
  simp [truncatedInverseCoeff]

theorem inv1 : truncatedPolynomialInverse 4 ℚ 1 = -vars 4 ℚ 1 / vars 4 ℚ 0 ^ 2 := by
  have h0 := vars_ne_zero 0
  rw [truncatedPolynomialInverse]
  simp [truncatedInverseCoeff]
  field_simp

theorem inv2 : truncatedPolynomialInverse 4 ℚ 2 =
    (vars 4 ℚ 1 ^ 2 - vars 4 ℚ 0 * vars 4 ℚ 2) / vars 4 ℚ 0 ^ 3 := by
  have h0 := vars_ne_zero 0
  rw [truncatedPolynomialInverse]
  simp [truncatedInverseCoeff, Fin.sum_univ_two]
  field_simp
  ring

theorem inv3 : truncatedPolynomialInverse 4 ℚ 3 =
    -(vars 4 ℚ 0 ^ 2 * vars 4 ℚ 3 - 2 * vars 4 ℚ 0 * vars 4 ℚ 1 * vars 4 ℚ 2 + vars 4 ℚ 1 ^ 3) /
      vars 4 ℚ 0 ^ 4 := by
  have h0 := vars_ne_zero 0
  rw [truncatedPolynomialInverse]
  simp [truncatedInverseCoeff, Fin.sum_univ_three, Fin.sum_univ_two]
  field_simp
  ring

end Inverse

/-! The power series maps at `f - 1 = g = x + 2x^2 + 3x^3`, whose powers are `g^2 = x^2 + 4x^3`
and `g^3 = x^3`. -/

theorem ideal_c : TruncatedPolynomialAlgebras.idealElement 4 ![(1 : ℚ), 2, 3] = ![0, 1, 2, 3] := by
  funext j
  fin_cases j <;> rfl

/-- The element `g = x + 2x^2 + 3x^3`. -/
noncomputable abbrev gE : TruncatedPolynomialAlgebras 4 ℚ := b.equivFun.symm ![0, 1, 2, 3]

theorem g_pow0 : ⇑(b.repr (gE ^ 0)) = ![1, 0, 0, 0] := by
  have h := elem 1 0 0 0
  push_cast at h
  rw [pow_zero, ← repr_elem ![1, 0, 0, 0], h]
  congr 2
  ring

theorem g_pow1 : ⇑(b.repr (gE ^ 1)) = ![0, 1, 2, 3] := by
  rw [pow_one]
  exact repr_elem _

theorem g_pow2 : ⇑(b.repr (gE ^ 2)) = ![0, 0, 1, 4] := by
  have hg := elem 0 1 2 3
  have h := elem 0 0 1 4
  push_cast at hg h
  rw [← repr_elem ![0, 0, 1, 4], h, gE, hg]
  congr 2
  linear_combination (9 * x ^ 2 + 12 * x + 10) * x_four

theorem g_pow3 : ⇑(b.repr (gE ^ 3)) = ![0, 0, 0, 1] := by
  have hg := elem 0 1 2 3
  have h := elem 0 0 0 1
  push_cast at hg h
  rw [← repr_elem ![0, 0, 0, 1], h, gE, hg]
  congr 2
  linear_combination (27 * x ^ 5 + 54 * x ^ 4 + 63 * x ^ 3 + 44 * x ^ 2 + 21 * x + 6) * x_four

/-- The coordinates `1, 2, 3` of `∑ k < 4, a_k g^k`. -/
theorem series_g (a : ℕ → ℚ) (o : Fin 3) :
    aeval ![(1 : ℚ), 2, 3] (TruncatedPolynomialAlgebras.seriesCoords 4 ℚ a o) =
      ![a 1 + 0 * a 2 + 0 * a 3, 2 * a 1 + a 2, 3 * a 1 + 4 * a 2 + a 3] o := by
  refine (TruncatedPolynomialAlgebras.aeval_seriesCoords 4 ℚ a ![1, 2, 3] o).trans ?_
  rw [ideal_c, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, g_pow0, g_pow1,
    g_pow2, g_pow3]
  fin_cases o <;> simp <;> ring

theorem units_four : ∀ k : ℕ, 0 < k → k < 4 → IsUnit (k : ℚ) := fun k hk _ =>
  isUnit_iff_ne_zero.mpr (by exact_mod_cast hk.ne')

/-- The exponential: `exp(g) = 1 + x + (5/2)x^2 + (31/6)x^3`. -/
example : (fun o => aeval ![(1 : ℚ), 2, 3] (powerSeriesExponential 4 ℚ units_four o)) =
    ![1, 5 / 2, 31 / 6] := by
  funext o
  rw [powerSeriesExponential, series_g]
  fin_cases o <;> simp [Nat.factorial] <;> norm_num

/-- The logarithm: `log(1 + g) = x + (3/2)x^2 + (4/3)x^3`. -/
example : (fun o => aeval ![(1 : ℚ), 2, 3] (powerSeriesLogarithm 4 ℚ units_four o)) =
    ![1, 3 / 2, 4 / 3] := by
  funext o
  rw [powerSeriesLogarithm, series_g]
  fin_cases o <;> simp <;> norm_num

/-- The power with exponent `3/2`: `(1 + g)^(3/2) = 1 + (3/2)x + (27/8)x^2 + (95/16)x^3`. -/
example : (fun o => aeval ![(1 : ℚ), 2, 3] (powerSeriesPower 4 ℚ (3 / 2) units_four o)) =
    ![3 / 2, 27 / 8, 95 / 16] := by
  funext o
  rw [powerSeriesPower, series_g]
  fin_cases o <;> simp [Nat.factorial, prod_range_succ] <;> norm_num

instance : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-- The square root: `√(1 + g) = 1 + (1/2)x + (7/8)x^2 + (17/16)x^3`, whose square is `1 + g`. -/
example : (fun o => aeval ![(1 : ℚ), 2, 3] (powerSeriesSquareRoot 4 ℚ o)) =
    ![1 / 2, 7 / 8, 17 / 16] := by
  funext o
  rw [powerSeriesSquareRoot, series_g]
  fin_cases o <;> simp [catalan_two] <;> norm_num

/-! Composition: for `f(t) := 1 - 2t + 3t^2 + t^3` and `g := 2 + x - x^2 + 2x^3`,
`f(g) mod x^4 = 17 + 22x - 13x^2 + 27x^3`. -/

example : (fun k => aeval (![1, -2, 3, 1, 2, 1, -1, 2] : Fin 8 → ℚ)
      (powerSeriesComposition 4 ℚ k)) = ![17, 22, -13, 27] := by
  have hg := elem 2 1 (-1) 2
  have hz := elem 17 22 (-13) 27
  push_cast at hg hz
  have hcast : ∀ i : Fin 4,
      (![1, -2, 3, 1, 2, 1, -1, 2] : Fin 8 → ℚ) (Fin.castAdd 4 i) = ![1, -2, 3, 1] i := by
    intro i
    fin_cases i <;> rfl
  have hv : (fun i : Fin 4 => (![1, -2, 3, 1, 2, 1, -1, 2] : Fin 8 → ℚ) (Fin.natAdd 4 i)) =
      b.repr (b.equivFun.symm ![2, 1, -1, 2]) := by
    rw [repr_elem]
    funext i
    fin_cases i <;> rfl
  have hsum : ∑ i : Fin 4,
      (![1, -2, 3, 1] : Fin 4 → ℚ) i • b.equivFun.symm ![2, 1, -1, 2] ^ (i : ℕ) =
        b.equivFun.symm ![17, 22, -13, 27] := by
    rw [Fin.sum_univ_four, hg, hz]
    have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.val_zero,
      Fin.val_one, Fin.val_two, h3, Algebra.smul_def, map_one, map_neg, map_ofNat,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_three]
    linear_combination (8 * x ^ 5 - 12 * x ^ 4 + 18 * x ^ 3 + 23 * x ^ 2 - 27 * x + 42) * x_four
  funext k
  simp only [powerSeriesComposition, map_sum, map_mul, aeval_X, aeval_coordPow, hcast, hv,
    coordPow_repr]
  rw [← repr_elem ![17, 22, -13, 27], ← hsum]
  simp [map_sum, map_smul]

end Catalogue.Tests.TruncatedPolynomialAlgebras
