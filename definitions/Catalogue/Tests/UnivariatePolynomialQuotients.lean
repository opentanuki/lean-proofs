import Catalogue.UnivariatePolynomialQuotients

/-! Checks of the univariate polynomial quotient definitions against the records O000395,
M001454, M001455, M001456, M001457, M001624, and M001625, for `f := x^3 + 2x^2 - x + 3` over `ℚ`.
The values were computed outside Lean from the records' text: the structure constants
`c_{m,k}` from the recurrence `c_{m+1,k} = c_{m,k-1} - f_k c_{m,n-1}` of the construction, products
and squares from the formulas `w_k = ∑ c_{i+j,k} u_i v_j` and
`s_k = ∑ c_{2i,k} u_i^2 + 2 ∑_{i<j} c_{i+j,k} u_i u_j`, the norm as `det(M_g)` and as the resultant
`Res(f, g)`, the trace as `∑ g_k τ_k` with the power sums `τ = (3, -2, 6)` of the roots of `f`,
the inverse by solving `M_u v = e_1`, and modular composition as the remainder of `a(g(x))`. -/

namespace Catalogue.Tests.UnivariatePolynomialQuotients

open Catalogue OpenTanuki MvPolynomial Module

/-- The polynomial `f := x^3 + 2x^2 - x + 3`. -/
noncomputable abbrev f : Polynomial ℚ :=
  Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.X + Polynomial.C 3

theorem hdeg : f.degree ≤ 3 := by
  unfold f
  compute_degree!

theorem hcoeff : f.coeff 3 = 1 := by
  simp [f, Polynomial.coeff_X, Polynomial.coeff_X_pow]

noncomputable abbrev b : Basis (Fin 3) ℚ (UnivariatePolynomialQuotients ℚ f) :=
  UnivariatePolynomialQuotients.basis 3 ℚ f hdeg hcoeff

/-- The class `x` of the variable. -/
noncomputable abbrev x : UnivariatePolynomialQuotients ℚ f := AdjoinRoot.root f

theorem x_cubed : x ^ 3 = -2 * x ^ 2 + x - 3 := by
  have h := AdjoinRoot.eval₂_root f
  simp only [f, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at h
  rw [show AdjoinRoot.of f 2 = 2 from map_ofNat _ 2, show AdjoinRoot.of f 3 = 3 from map_ofNat _ 3]
    at h
  linear_combination h

theorem basis_apply (i : Fin 3) : b i = x ^ (i : ℕ) :=
  monicQuotientBasis_apply _ _ _ _ i

theorem b0 : b 0 = 1 := by rw [basis_apply, Fin.val_zero, pow_zero]

theorem b1 : b 1 = x := by rw [basis_apply, Fin.val_one, pow_one]

theorem b2 : b 2 = x ^ 2 := by rw [basis_apply, Fin.val_two]

/-- The element with integer coordinates `c₀, c₁, c₂` is `c₀ + c₁ x + c₂ x^2`. -/
theorem elem (c₀ c₁ c₂ : ℤ) :
    b.equivFun.symm ![(c₀ : ℚ), c₁, c₂] = (c₀ : AdjoinRoot f) + c₁ * x + c₂ * x ^ 2 := by
  simp [Basis.equivFun_symm_apply, Fin.sum_univ_three, basis_apply, Algebra.smul_def]

theorem repr_elem (c : Fin 3 → ℚ) : b.repr (b.equivFun.symm c) = c := by
  funext i
  rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-! Products of basis elements: `x^i x^j = ∑ c_{i+j,k} x^k`, with `c_3 = (-3, 1, -2)` and
`c_4 = (6, -5, 5)`. -/

example : b 1 * b 1 = b 2 := by
  rw [b1, b2]
  ring

example : b 1 * b 2 = -3 * b 0 + b 1 - 2 * b 2 := by
  rw [b0, b1, b2]
  linear_combination x_cubed

example : b 2 * b 2 = 6 * b 0 - 5 * b 1 + 5 * b 2 := by
  rw [b0, b1, b2]
  linear_combination (x - 2) * x_cubed

/-! Multiplication: `(1 + 2x - x^2)(3 - x + 2x^2) = -24 + 20x - 23x^2`. -/

example : univariatePolynomialQuotientMultiplication ℚ f (b.equivFun.symm ![1, 2, -1])
    (b.equivFun.symm ![3, -1, 2]) = b.equivFun.symm ![-24, 20, -23] := by
  have h := elem 1 2 (-1)
  have h' := elem 3 (-1) 2
  have h'' := elem (-24) 20 (-23)
  push_cast at h h' h''
  rw [univariatePolynomialQuotientMultiplication, LinearMap.mul_apply', h, h', h'']
  linear_combination (9 - 2 * x) * x_cubed

/-! Squaring: the coordinates of the square of `1 + 2x - x^2` are `(19, -5, 15)`. -/

example :
    (fun k => eval ![1, 2, -1] (univariatePolynomialQuotientSquaring 3 ℚ f hdeg hcoeff k)) =
      ![19, -5, 15] := by
  have hsq : b.equivFun.symm ![1, 2, -1] * b.equivFun.symm ![1, 2, -1] =
      b.equivFun.symm ![19, -5, 15] := by
    have h := elem 1 2 (-1)
    have h' := elem 19 (-5) 15
    push_cast at h h'
    rw [h, h']
    linear_combination (x - 6) * x_cubed
  funext k
  have e := eval_diagonalPolynomial b b (LinearMap.mul ℚ (UnivariatePolynomialQuotients ℚ f))
    (b.equivFun.symm ![1, 2, -1]) k
  rw [repr_elem, LinearMap.mul_apply', hsq, repr_elem] at e
  exact e

/-! The inverse of `-2 + 2x + x^2`, whose norm is `1`, is `1 - x + x^2`. -/

example :
    let P := mulMatrixPolynomial b
    let N := P.adjugate.mulVec fun o => C (b.repr 1 o)
    (∀ k, univariatePolynomialQuotientInverse 3 ℚ f hdeg hcoeff k =
        algebraMap _ (StraightLine.Division.RatFun 3 ℚ) (N k) / algebraMap _ _ P.det) ∧
      aeval (![-2, 2, 1] : Fin 3 → ℚ) P.det ≠ 0 ∧
      ∀ k, aeval (![-2, 2, 1] : Fin 3 → ℚ) (N k) =
        aeval (![-2, 2, 1] : Fin 3 → ℚ) P.det * ![1, -1, 1] k := by
  have hinv : b.equivFun.symm ![-2, 2, 1] * b.equivFun.symm ![1, -1, 1] = 1 := by
    have h := elem (-2) 2 1
    have h' := elem 1 (-1) 1
    push_cast at h h'
    rw [h, h']
    linear_combination (x - 1) * x_cubed
  have h := inverseRational_spec b _ _ hinv (by rw [mul_comm]; exact hinv)
  rw [repr_elem, repr_elem] at h
  exact h

/-! The norm of `g := 2 + x - 3x^2` is `det(M_g) = Res(f, g) = -575`. -/

example :
    aeval (![2, 1, -3] : Fin 3 → ℚ) (univariatePolynomialQuotientNorm 3 ℚ f hdeg hcoeff 0) =
      -575 := by
  have hg := elem 2 1 (-3)
  push_cast at hg
  have h0 : b.equivFun.symm ![2, 1, -3] * b 0 = b.equivFun.symm ![2, 1, -3] := by
    rw [b0, mul_one]
  have h1 : b.equivFun.symm ![2, 1, -3] * b 1 = b.equivFun.symm ![9, -1, 7] := by
    have h' := elem 9 (-1) 7
    push_cast at h'
    rw [b1, hg, h']
    linear_combination (-3) * x_cubed
  have h2 : b.equivFun.symm ![2, 1, -3] * b 2 = b.equivFun.symm ![-21, 16, -15] := by
    have h' := elem (-21) 16 (-15)
    push_cast at h'
    rw [b2, hg, h']
    linear_combination (7 - 3 * x) * x_cubed
  have e := aeval_normPolynomial b (b.equivFun.symm ![2, 1, -3]) 0
  rw [repr_elem] at e
  rw [univariatePolynomialQuotientNorm]
  refine e.trans ?_
  rw [Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, h0, h1, h2, repr_elem]
  norm_num

/-! The trace of `g := 2 + x - 3x^2` is `2·3 + 1·(-2) - 3·6 = -14`. -/

example : univariatePolynomialQuotientTrace 3 ℚ f hdeg hcoeff (b.equivFun.symm ![2, 1, -3]) 0 =
    -14 := by
  have hg := elem 2 1 (-3)
  push_cast at hg
  have h0 : b.equivFun.symm ![2, 1, -3] * b 0 = b.equivFun.symm ![2, 1, -3] := by
    rw [b0, mul_one]
  have h1 : b.equivFun.symm ![2, 1, -3] * b 1 = b.equivFun.symm ![9, -1, 7] := by
    have h' := elem 9 (-1) 7
    push_cast at h'
    rw [b1, hg, h']
    linear_combination (-3) * x_cubed
  have h2 : b.equivFun.symm ![2, 1, -3] * b 2 = b.equivFun.symm ![-21, 16, -15] := by
    have h' := elem (-21) 16 (-15)
    push_cast at h'
    rw [b2, hg, h']
    linear_combination (7 - 3 * x) * x_cubed
  rw [univariatePolynomialQuotientTrace, traceForm_apply, Fin.sum_univ_three, h0, h1, h2]
  simp only [repr_elem]
  norm_num

/-! Modular composition: for `a(t) := 1 - 2t + 3t^2` and `g := 2 + x - 3x^2`,
`a(g) mod f = 225 - 143x + 144x^2`. -/

example : (fun k => aeval (![1, -2, 3, 2, 1, -3] : Fin 6 → ℚ)
      (modularComposition 3 ℚ f hdeg hcoeff k)) = ![225, -143, 144] := by
  have hg := elem 2 1 (-3)
  have hz := elem 225 (-143) 144
  push_cast at hg hz
  have hcast : ∀ i : Fin 3,
      (![1, -2, 3, 2, 1, -3] : Fin 6 → ℚ) (Fin.castAdd 3 i) = ![1, -2, 3] i := by
    intro i
    fin_cases i <;> rfl
  have hv : (fun i : Fin 3 => (![1, -2, 3, 2, 1, -3] : Fin 6 → ℚ) (Fin.natAdd 3 i)) =
      b.repr (b.equivFun.symm ![2, 1, -3]) := by
    rw [repr_elem]
    funext i
    fin_cases i <;> rfl
  have hsum : ∑ i : Fin 3, (![1, -2, 3] : Fin 3 → ℚ) i • b.equivFun.symm ![2, 1, -3] ^ (i : ℕ) =
      b.equivFun.symm ![225, -143, 144] := by
    rw [Fin.sum_univ_three, hg, hz]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.val_zero,
      Fin.val_one, Fin.val_two, Algebra.smul_def, map_one, map_neg, map_ofNat, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (27 * x - 72) * x_cubed
  funext k
  simp only [modularComposition, map_sum, map_mul, aeval_X, aeval_coordPow, hcast, hv,
    coordPow_repr]
  rw [← repr_elem ![225, -143, 144], ← hsum]
  simp [map_sum, map_smul]

end Catalogue.Tests.UnivariatePolynomialQuotients
