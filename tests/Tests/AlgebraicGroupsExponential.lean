import OpenTanuki.AlgebraicGroups.Exponential

/-! Tests of the truncated exponential against values computed independently with sympy
(`Matrix.exp`): the exponential of `[[0, 1, 2], [0, 0, 3], [0, 0, 0]]` is
`[[1, 1, 7/2], [0, 1, 3], [0, 0, 1]]`, also through the coordinate polynomials; and for the
commuting matrices `X`, `Y` of multiplication by `s` and `t` on `𝔽₂[s, t]/(s², t²)`, with
`X² = Y² = 0` and `XY ≠ 0`, the truncation `exp₂` is not multiplicative, so the bound
`N ≥ a + b - 1` of `expTrunc_add_of_commute` cannot be lowered to `N ≥ max a b`. -/

namespace Tests.AlgebraicGroupsExponential

open OpenTanuki OpenTanuki.AlgebraicGroups Matrix

/-- A nilpotent upper triangular matrix. -/
def X : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 2; 0, 0, 3; 0, 0, 0]

theorem X_pow_three : X ^ 3 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

theorem expTrunc_X : expTrunc ℚ 3 X = !![1, 1, 7/2; 0, 1, 3; 0, 0, 1] := by
  simp only [expTrunc, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
    Ring.inverse_eq_inv']
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [X, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

theorem expPoly_X (i : Fin (3 * 3)) :
    MvPolynomial.aeval (vecOfMatrix X) (expPoly ℚ 3 3 i) =
      vecOfMatrix !![(1 : ℚ), 1, 7/2; 0, 1, 3; 0, 0, 1] i := by
  rw [aeval_expPoly, expTrunc_X]

theorem expTrunc_X_eq_exp : expTrunc ℚ 3 X = IsNilpotent.exp X :=
  expTrunc_eq_exp X_pow_three

/-- Multiplication by `s` on `𝔽₂[s, t]/(s², t²)` in the basis `1, s, t, st`. -/
def Xs : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0]

/-- Multiplication by `t` on `𝔽₂[s, t]/(s², t²)` in the basis `1, s, t, st`. -/
def Ys : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 1, 0, 0]

theorem Xs_commute : Commute Xs Ys := by
  change Xs * Ys = Ys * Xs
  decide

theorem Xs_sq : Xs ^ 2 = 0 := by decide

theorem Ys_sq : Ys ^ 2 = 0 := by decide

theorem expTrunc_two (Z : Matrix (Fin 4) (Fin 4) (ZMod 2)) : expTrunc (ZMod 2) 2 Z = 1 + Z := by
  simp only [expTrunc, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Ring.inverse_one, one_smul, zero_add, pow_zero, pow_one, Nat.mul_one]

theorem expTrunc_two_not_mul :
    expTrunc (ZMod 2) 2 (Xs + Ys) ≠ expTrunc (ZMod 2) 2 Xs * expTrunc (ZMod 2) 2 Ys := by
  rw [expTrunc_two, expTrunc_two, expTrunc_two]
  decide

end Tests.AlgebraicGroupsExponential
