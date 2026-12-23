import Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings

/-! Checks against the records O000104 (Matrix algebras over truncated polynomial rings), M000303,
M000647, M000648, M000038, M000039, M000649, and M000650: the basis elements `t^k E_ij` and their
products `(t^k E_ij)(t^l E_rs) = δ_jr t^{k+l} E_is` with `t^d = 0`, the commutator and transpose of
basis elements, the square and the trace of the matrix with the coordinates `1, …, 8` in
`M_2(ℤ[t]/(t²))`, the determinant of the generic `2 × 2` matrix over `ℤ[t]/(t²)`, whose coefficient
of `t` is `a_0 d_1 + a_1 d_0 - b_0 c_1 - b_1 c_0`, the inverse `a⁻¹ - b a⁻² t` of `a + bt`, and the
inverse of `((1, 2 + t), (t, 3))` over `ℚ`, with the expected values computed outside Lean. -/

namespace Catalogue.Tests.MatrixAlgebrasOverTruncatedPolynomialRings

open Catalogue OpenTanuki MvPolynomial Module

/-- The basis element `t^k E_ij` of `M_n(ℤ[t]/(t^d))`. -/
noncomputable abbrev e (n d : ℕ) (k : Fin d) (i j : Fin n) :
    MatrixAlgebrasOverTruncatedPolynomialRings n d ℤ :=
  MatrixAlgebrasOverTruncatedPolynomialRings.basis n d ℤ
    (finProdFinEquiv (k, finProdFinEquiv (i, j)))

/-- The basis element of index `n² k + n i + j` is `t^k E_ij`. -/
theorem e_eq (n d : ℕ) (k : Fin d) (i j : Fin n) :
    e n d k i j = Matrix.single i j (AdjoinRoot.root (Polynomial.X ^ d) ^ (k : ℕ)) := by
  rw [e, MatrixAlgebrasOverTruncatedPolynomialRings.basis, matrixBasisOver_apply,
    TruncatedCoefficients.basis, monicQuotientBasis_apply]

/-- `t^d = 0` in `ℤ[t]/(t^d)`. -/
theorem root_pow_self (d : ℕ) : AdjoinRoot.root (Polynomial.X ^ d : Polynomial ℤ) ^ d = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

/-- `(t E_12)(E_21) = t E_11` (indices from `1`). -/
example : matrixMultiplicationOverTruncatedPolynomials 2 2 ℤ (e 2 2 1 0 1) (e 2 2 0 1 0) =
    e 2 2 1 0 0 := by
  rw [matrixMultiplicationOverTruncatedPolynomials, LinearMap.mul_apply', e_eq, e_eq, e_eq,
    Matrix.single_mul_single_same]
  simp

/-- `(t E_11)(t E_11) = t² E_11 = 0` in `M_2(ℤ[t]/(t²))`. -/
example : e 2 2 1 0 0 * e 2 2 1 0 0 = 0 := by
  rw [e_eq, Matrix.single_mul_single_same]
  simp [← pow_two, root_pow_self]

/-- `(t E_11)(t E_11) = t² E_11` in `M_2(ℤ[t]/(t³))`. -/
example : e 2 3 1 0 0 * e 2 3 1 0 0 = e 2 3 2 0 0 := by
  simp only [e_eq]
  rw [Matrix.single_mul_single_same, ← pow_add]
  rfl

/-- `[E_12, t E_21] = t E_11 - t E_22`. -/
example : matrixCommutatorOverTruncatedPolynomials 2 2 ℤ (e 2 2 0 0 1) (e 2 2 1 1 0) =
    e 2 2 1 0 0 - e 2 2 1 1 1 := by
  simp only [matrixCommutatorOverTruncatedPolynomials, LinearMap.mk₂_apply, e_eq,
    Matrix.single_mul_single_same]
  simp

/-- The transpose of `t E_12` is `t E_21`. -/
example : matrixTransposeOverTruncatedPolynomials 2 2 ℤ (e 2 2 1 0 1) = e 2 2 1 1 0 := by
  simp [matrixTransposeOverTruncatedPolynomials, e_eq]

/-- The `2 × 2` matrix over `S[y]/(g)` with the coordinates `a_0, a_1, a_2, a_3` at `1` and
`b_0, b_1, b_2, b_3` at `y`, each in row-major order. -/
theorem quotientMatrixOfCoords_two {S : Type*} [CommRing S] (g : Polynomial S)
    (a0 a1 a2 a3 b0 b1 b2 b3 : S) :
    quotientMatrixOfCoords g 2 2 ![a0, a1, a2, a3, b0, b1, b2, b3] =
      !![a0 • 1 + b0 • AdjoinRoot.root g, a1 • 1 + b1 • AdjoinRoot.root g;
        a2 • 1 + b2 • AdjoinRoot.root g, a3 • 1 + b3 • AdjoinRoot.root g] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quotientMatrixOfCoords, Fin.sum_univ_two] <;> rfl

/-- `t² = 0` in `R[t]/(t²)`. -/
theorem root_sq_eq_zero (R : Type*) [CommRing R] :
    AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial R) ^ 2 = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

/-- The trace of `X = ((1 + 5t, 2 + 6t), (3 + 7t, 4 + 8t))`, with the coordinates `1, …, 8`, is
`5 + 13t`. -/
example : matrixTraceOverTruncatedPolynomials 2 2 ℤ
    ((MatrixAlgebrasOverTruncatedPolynomialRings.basis 2 2 ℤ).equivFun.symm
      ![1, 2, 3, 4, 5, 6, 7, 8]) = (TruncatedCoefficients.basis 2 ℤ).equivFun.symm ![5, 13] := by
  rw [MatrixAlgebrasOverTruncatedPolynomialRings.basis, TruncatedCoefficients.basis,
    ← quotientMatrixOfCoords_eq, quotientMatrixOfCoords_two, Basis.equivFun_symm_apply]
  simp [matrixTraceOverTruncatedPolynomials, Matrix.trace, Fin.sum_univ_two,
    monicQuotientBasis_apply]
  ring

/-- The square of `X = ((1 + 5t, 2 + 6t), (3 + 7t, 4 + 8t))` is
`((7 + 42t, 10 + 56t), (15 + 74t, 22 + 96t))`. -/
example : (fun o => eval ![1, 2, 3, 4, 5, 6, 7, 8]
    (matrixSquaringOverTruncatedPolynomials 2 2 ℤ o)) = ![7, 10, 15, 22, 42, 56, 74, 96] := by
  unfold matrixSquaringOverTruncatedPolynomials
  apply eval_diagonalPolynomial_mul
  rw [MatrixAlgebrasOverTruncatedPolynomialRings.basis, TruncatedCoefficients.basis,
    ← quotientMatrixOfCoords_eq, ← quotientMatrixOfCoords_eq, quotientMatrixOfCoords_two,
    quotientMatrixOfCoords_two, Matrix.mul_fin_two]
  have hr := root_sq_eq_zero ℤ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zsmul_eq_mul]
  · linear_combination 67 * hr
  · linear_combination 78 * hr
  · linear_combination 91 * hr
  · linear_combination 106 * hr

/-- Squaring at the coordinates of `E_11`, an idempotent, gives back these coordinates. -/
example : (fun o => eval (Pi.single (finProdFinEquiv ((0 : Fin 2), finProdFinEquiv
    ((0 : Fin 2), (0 : Fin 2)))) 1) (matrixSquaringOverTruncatedPolynomials 2 2 ℤ o)) =
      Pi.single (finProdFinEquiv ((0 : Fin 2), finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))) 1 := by
  funext o
  have h := eval_diagonalPolynomial (MatrixAlgebrasOverTruncatedPolynomialRings.basis 2 2 ℤ)
    (MatrixAlgebrasOverTruncatedPolynomialRings.basis 2 2 ℤ)
    (LinearMap.mul ℤ (MatrixAlgebrasOverTruncatedPolynomialRings 2 2 ℤ)) (e 2 2 0 0 0) o
  rw [Basis.repr_self, LinearMap.mul_apply', show e 2 2 0 0 0 * e 2 2 0 0 0 = e 2 2 0 0 0 by
    rw [e_eq, Matrix.single_mul_single_same]; simp, Basis.repr_self] at h
  simpa [Finsupp.single_eq_pi_single, matrixSquaringOverTruncatedPolynomials] using h

section Determinant

/-- The coordinate of `t^k` in the entry `(i, j)` of the generic `2 × 2` matrix over `ℤ[t]/(t²)`. -/
noncomputable abbrev v (k i j : Fin 2) : MvPolynomial (Fin (2 * (2 * 2))) ℤ :=
  X (finProdFinEquiv (k, finProdFinEquiv (i, j)))

/-- The determinant of the generic `2 × 2` matrix over `ℤ[t]/(t²)`, written in the basis `1, t`. -/
theorem det_two_two : (quotientMatrixOfCoords
    ((Polynomial.X ^ 2 : Polynomial ℤ).map (algebraMap ℤ (MvPolynomial (Fin (2 * (2 * 2))) ℤ))) 2 2
      X).det =
    (mapQuotientBasis (MvPolynomial (Fin (2 * (2 * 2))) ℤ) (Polynomial.X ^ 2) 2
      (Polynomial.degree_X_pow_le 2) (Polynomial.coeff_X_pow_self 2)).equivFun.symm
        ![v 0 0 0 * v 0 1 1 - v 0 0 1 * v 0 1 0,
          v 0 0 0 * v 1 1 1 + v 1 0 0 * v 0 1 1 - v 0 0 1 * v 1 1 0 - v 1 0 1 * v 0 1 0] := by
  have hr : AdjoinRoot.root ((Polynomial.X ^ 2 : Polynomial ℤ).map
      (algebraMap ℤ (MvPolynomial (Fin (2 * (2 * 2))) ℤ))) ^ 2 = 0 := by
    rw [Polynomial.map_pow, Polynomial.map_X, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
  simp only [quotientMatrixOfCoords, Matrix.det_fin_two, Matrix.of_apply, Fin.sum_univ_two,
    Basis.equivFun_symm_apply, mapQuotientBasis, monicQuotientBasis_apply, Algebra.smul_def]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_sub, map_add, map_mul]
  linear_combination (algebraMap _ (AdjoinRoot _) (v 1 0 0) * algebraMap _ _ (v 1 1 1) -
    algebraMap _ _ (v 1 0 1) * algebraMap _ _ (v 1 1 0)) * hr

/-- The determinant of a `2 × 2` matrix over `ℤ[t]/(t²)` has the constant term `a_0 d_0 - b_0 c_0`
and the coefficient `a_0 d_1 + a_1 d_0 - b_0 c_1 - b_1 c_0` of `t`, for the entries `a_0 + a_1 t`,
`b_0 + b_1 t`, `c_0 + c_1 t`, and `d_0 + d_1 t`. -/
example : matrixDeterminantOverTruncatedPolynomials 2 2 ℤ =
    ![v 0 0 0 * v 0 1 1 - v 0 0 1 * v 0 1 0,
      v 0 0 0 * v 1 1 1 + v 1 0 0 * v 0 1 1 - v 0 0 1 * v 1 1 0 - v 1 0 1 * v 0 1 0] := by
  funext k
  rw [matrixDeterminantOverTruncatedPolynomials, quotientDeterminant, det_two_two,
    Basis.equivFun_symm_apply, Basis.repr_sum_self]

end Determinant

section Inverse

variable (F : Type*) [Field F]

/-- The basis `1, t` of `F(x)[t]/(t²)`. -/
noncomputable abbrev tb := mapQuotientBasis (StraightLine.Division.RatFun (2 * (1 * 1)) F)
  (Polynomial.X ^ 2 : Polynomial F) 2 (Polynomial.degree_X_pow_le 2)
  (Polynomial.coeff_X_pow_self 2)

/-- The coordinates `a, b` of the entry `a + bt` of the generic `1 × 1` matrix. -/
noncomputable abbrev cv (k : Fin 2) : StraightLine.Division.RatFun (2 * (1 * 1)) F :=
  StraightLine.Division.vars _ F (finProdFinEquiv (k, finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))))

/-- The inverse of `a + bt` in `F[t]/(t²)` is `a⁻¹ - b a⁻² t`. -/
example : (fun k : Fin 2 => matrixInverseOverTruncatedPolynomials 1 2 F
    (finProdFinEquiv (k, finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))))) =
      ![(cv F 0)⁻¹, -(cv F 1 * (cv F 0)⁻¹ ^ 2)] := by
  have ha : cv F 0 ≠ 0 := StraightLine.Division.vars_ne_zero _
  have hr : AdjoinRoot.root ((Polynomial.X ^ 2 : Polynomial F).map
      (algebraMap F (StraightLine.Division.RatFun (2 * (1 * 1)) F))) ^ 2 = 0 := by
    rw [Polynomial.map_pow, Polynomial.map_X, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
  have hx : (tb F).equivFun.symm ![cv F 0, cv F 1] *
      (tb F).equivFun.symm ![(cv F 0)⁻¹, -(cv F 1 * (cv F 0)⁻¹ ^ 2)] = 1 := by
    simp only [Basis.equivFun_symm_apply, Fin.sum_univ_two, mapQuotientBasis,
      monicQuotientBasis_apply, Algebra.smul_def, Fin.isValue, Fin.val_zero, pow_zero, mul_one,
      Fin.val_one, pow_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    set A := algebraMap (StraightLine.Division.RatFun (2 * (1 * 1)) F) (AdjoinRoot
      ((Polynomial.X ^ 2 : Polynomial F).map
        (algebraMap F (StraightLine.Division.RatFun (2 * (1 * 1)) F))))
    have h1 : A (cv F 0) * A (cv F 0)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    have h2 : A (cv F 0) * A (-(cv F 1 * (cv F 0)⁻¹ ^ 2)) + A (cv F 1) * A (cv F 0)⁻¹ = 0 := by
      rw [← map_mul, ← map_mul, ← map_add]
      field_simp
      simp
    linear_combination h1 + AdjoinRoot.root _ * h2 +
      A (cv F 1) * A (-(cv F 1 * (cv F 0)⁻¹ ^ 2)) * hr
  have hX : (quotientMatrixOfCoords ((Polynomial.X ^ 2 : Polynomial F).map
      (algebraMap F (StraightLine.Division.RatFun (2 * (1 * 1)) F))) 2 1
        (StraightLine.Division.vars (2 * (1 * 1)) F)) 0 0 =
      (tb F).equivFun.symm ![cv F 0, cv F 1] := by
    simp [quotientMatrixOfCoords, Basis.equivFun_symm_apply, Fin.sum_univ_two, mapQuotientBasis,
      monicQuotientBasis_apply]
  let u : (AdjoinRoot ((Polynomial.X ^ 2 : Polynomial F).map
      (algebraMap F (StraightLine.Division.RatFun (2 * (1 * 1)) F))))ˣ :=
    ⟨_, _, hx, (mul_comm _ _).trans hx⟩
  have hinv : Ring.inverse ((tb F).equivFun.symm ![cv F 0, cv F 1]) =
      (tb F).equivFun.symm ![(cv F 0)⁻¹, -(cv F 1 * (cv F 0)⁻¹ ^ 2)] :=
    Ring.inverse_unit u
  funext k
  simp only [matrixInverseOverTruncatedPolynomials, quotientInverse, quotientInverseAt,
    Equiv.symm_apply_apply,
    Matrix.det_fin_one, Matrix.adjugate_fin_one, Matrix.smul_apply, smul_eq_mul]
  rw [hX, hinv]
  have h1 (i j : Fin 1) : (1 : Matrix (Fin 1) (Fin 1) (AdjoinRoot ((Polynomial.X ^ 2 :
      Polynomial F).map (algebraMap F (StraightLine.Division.RatFun (2 * (1 * 1)) F))))) i j =
        1 := by
    rw [Subsingleton.elim i j, Matrix.one_apply_eq]
  erw [h1]
  rw [mul_one ((tb F).equivFun.symm ![(cv F 0)⁻¹, -(cv F 1 * (cv F 0)⁻¹ ^ 2)])]
  exact congrFun ((tb F).equivFun.apply_symm_apply _) k

/-- The rational map M000650 is `quotientInverseAt` at the variables. At the point
`X = ((1, 2 + t), (t, 3))` over `ℚ`, with `det X = 3 - 2t`, the formula gives
`X⁻¹ = ((1 + 2/3 t, -2/3 - 7/9 t), (-1/3 t, 1/3 + 2/9 t))`, since `X W = 9` for
`W = ((9 + 6t, -6 - 7t), (-3t, 3 + 2t))`. -/
example : quotientInverseAt (Polynomial.X ^ 2 : Polynomial ℚ) 2 2 (Polynomial.degree_X_pow_le 2)
    (Polynomial.coeff_X_pow_self 2) ![1, 2, 0, 3, 0, 1, 1, 0] =
      ![1, -2 / 3, 0, 1 / 3, 2 / 3, -7 / 9, -1 / 3, 2 / 9] := by
  rw [quotientInverseAt_eq _ 2 2 _ _ _ ![9, -6, 0, 3, 6, -7, -3, 2] 9 (by norm_num)]
  · funext o
    fin_cases o <;> norm_num
  · rw [quotientMatrixOfCoords_two, quotientMatrixOfCoords_two, Matrix.mul_fin_two]
    have hr := root_sq_eq_zero ℚ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.smul_def, map_ofNat]
    · linear_combination -3 * hr
    · linear_combination 2 * hr
    · linear_combination 6 * hr
    · linear_combination -7 * hr

end Inverse

end Catalogue.Tests.MatrixAlgebrasOverTruncatedPolynomialRings
