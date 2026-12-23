import Catalogue.MatrixAlgebrasOverFieldExtensions

/-! Checks against the records O000105 (Matrix algebras over field extensions), M000304, M000651,
M000652, M000040, M000041, M000653, and M000654, for `K = ℚ`, `g = y² + 1`, and `n = 2`, so that
`L = ℚ(i)` with `y² = -1`: the basis elements `y^k E_ij` and their products with the reduction
`y² = -1`, the commutator and transpose of basis elements, the square and the trace of the matrix
with the coordinates `1, …, 8`, squaring at the coordinates of a basis element, the determinant of
the generic `2 × 2` matrix, with the coordinates `a_0 d_0 - a_1 d_1 - b_0 c_0 + b_1 c_1` and
`a_0 d_1 + a_1 d_0 - b_0 c_1 - b_1 c_0`, and the inverse of `((1, y), (1, 2))`; and, over every
field `F` with `g = y² + 1`, the inverse `(a - by)/(a² + b²)` of `a + by` in `F(x)[y]/(y² + 1)`.
The expected values are computed outside Lean. -/

namespace Catalogue.Tests.MatrixAlgebrasOverFieldExtensions

open Catalogue OpenTanuki MvPolynomial Module

/-- The polynomial `y² + 1` over `ℚ`. -/
noncomputable abbrev g : Polynomial ℚ := Polynomial.X ^ 2 + 1

/-- `y² + 1` has degree at most `2`. -/
theorem hdeg : g.degree ≤ 2 := by
  unfold g
  compute_degree!

/-- The coefficient of `y²` in `y² + 1` is `1`. -/
theorem hcoeff : g.coeff 2 = 1 := by
  simp [g, Polynomial.coeff_one]

/-- The basis element `y^k E_ij` of `M_2(ℚ(i))`. -/
noncomputable abbrev e (k : Fin 2) (i j : Fin 2) : MatrixAlgebrasOverFieldExtensions 2 ℚ g :=
  MatrixAlgebrasOverFieldExtensions.basis 2 2 ℚ g hdeg hcoeff
    (finProdFinEquiv (k, finProdFinEquiv (i, j)))

/-- The basis element of index `4k + 2i + j` is `y^k E_ij`. -/
theorem e_eq (k : Fin 2) (i j : Fin 2) :
    e k i j = Matrix.single i j (AdjoinRoot.root g ^ (k : ℕ)) := by
  rw [e, MatrixAlgebrasOverFieldExtensions.basis, matrixBasisOver_apply, monicQuotientBasis_apply]

/-- `y² = -1` in `ℚ[y]/(y² + 1)`. -/
theorem root_sq : AdjoinRoot.root g ^ 2 = -1 := by
  have h : AdjoinRoot.root g ^ 2 + 1 = 0 := by
    rw [← AdjoinRoot.mk_X, ← map_pow, ← map_one (AdjoinRoot.mk g), ← map_add, AdjoinRoot.mk_self]
  linear_combination h

/-- `E_ij` with the entry `-1` is `-E_ij`. -/
theorem single_neg_one (i j : Fin 2) :
    Matrix.single i j (-1 : AdjoinRoot g) = -Matrix.single i j 1 := by
  ext a b
  simp only [Matrix.single_apply, Matrix.neg_apply]
  split_ifs <;> simp

/-- `(y E_12)(y E_21) = -E_11` (indices from `1`). -/
example : matrixMultiplicationOverFieldExtensions 2 ℚ g (e 1 0 1) (e 1 1 0) = -e 0 0 0 := by
  rw [matrixMultiplicationOverFieldExtensions, LinearMap.mul_apply']
  simp only [e_eq]
  rw [Matrix.single_mul_single_same, ← pow_add]
  simp [root_sq, single_neg_one]

/-- `[E_12, y E_21] = y E_11 - y E_22`. -/
example : matrixCommutatorOverFieldExtensions 2 ℚ g (e 0 0 1) (e 1 1 0) = e 1 0 0 - e 1 1 1 := by
  simp only [matrixCommutatorOverFieldExtensions, LinearMap.mk₂_apply, e_eq,
    Matrix.single_mul_single_same]
  simp

/-- The transpose of `y E_12` is `y E_21`. -/
example : matrixTransposeOverFieldExtensions 2 ℚ g (e 1 0 1) = e 1 1 0 := by
  simp [matrixTransposeOverFieldExtensions, e_eq]

/-- The `2 × 2` matrix over `S[y]/(g)` with the coordinates `a_0, a_1, a_2, a_3` at `1` and
`b_0, b_1, b_2, b_3` at `y`, each in row-major order. -/
theorem quotientMatrixOfCoords_two {S : Type*} [CommRing S] (g : Polynomial S)
    (a0 a1 a2 a3 b0 b1 b2 b3 : S) :
    quotientMatrixOfCoords g 2 2 ![a0, a1, a2, a3, b0, b1, b2, b3] =
      !![a0 • 1 + b0 • AdjoinRoot.root g, a1 • 1 + b1 • AdjoinRoot.root g;
        a2 • 1 + b2 • AdjoinRoot.root g, a3 • 1 + b3 • AdjoinRoot.root g] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quotientMatrixOfCoords, Fin.sum_univ_two] <;> rfl

/-- The trace of `X = ((1 + 5y, 2 + 6y), (3 + 7y, 4 + 8y))`, with the coordinates `1, …, 8`, is
`5 + 13y`. -/
example : matrixTraceOverFieldExtensions 2 ℚ g
    ((MatrixAlgebrasOverFieldExtensions.basis 2 2 ℚ g hdeg hcoeff).equivFun.symm
      ![1, 2, 3, 4, 5, 6, 7, 8]) = (monicQuotientBasis g 2 hdeg hcoeff).equivFun.symm ![5, 13] := by
  rw [MatrixAlgebrasOverFieldExtensions.basis, ← quotientMatrixOfCoords_eq,
    quotientMatrixOfCoords_two, Basis.equivFun_symm_apply]
  simp [matrixTraceOverFieldExtensions, Matrix.trace, Fin.sum_univ_two, monicQuotientBasis_apply,
    Algebra.smul_def, map_ofNat]
  ring

/-- The square of `X = ((1 + 5y, 2 + 6y), (3 + 7y, 4 + 8y))` with `y² = -1` is
`((-60 + 42y, -68 + 56y), (-76 + 74y, -84 + 96y))`. -/
example : (fun o => eval ![1, 2, 3, 4, 5, 6, 7, 8]
    (matrixSquaringOverFieldExtensions 2 2 ℚ g hdeg hcoeff o)) =
      ![-60, -68, -76, -84, 42, 56, 74, 96] := by
  unfold matrixSquaringOverFieldExtensions
  apply eval_diagonalPolynomial_mul
  rw [MatrixAlgebrasOverFieldExtensions.basis, ← quotientMatrixOfCoords_eq,
    ← quotientMatrixOfCoords_eq, quotientMatrixOfCoords_two, quotientMatrixOfCoords_two,
    Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Algebra.smul_def, map_ofNat]
  · linear_combination 67 * root_sq
  · linear_combination 78 * root_sq
  · linear_combination 91 * root_sq
  · linear_combination 106 * root_sq

/-- The rational map M000654 is `quotientInverseAt` at the variables. At the point
`X = ((1, y), (1, 2))`, with `det X = 2 - y`, the formula gives
`X⁻¹ = ((4/5 + 2/5 y, 1/5 - 2/5 y), (-2/5 - 1/5 y, 2/5 + 1/5 y))`, since `X W = 5` for
`W = ((4 + 2y, 1 - 2y), (-2 - y, 2 + y))`. -/
example : quotientInverseAt g 2 2 hdeg hcoeff ![1, 0, 1, 2, 0, 1, 0, 0] =
    ![4 / 5, 1 / 5, -2 / 5, 2 / 5, 2 / 5, -2 / 5, -1 / 5, 1 / 5] := by
  rw [quotientInverseAt_eq _ 2 2 _ _ _ ![4, 1, -2, 2, 2, -2, -1, 1] 5 (by norm_num)]
  · funext o
    fin_cases o <;> norm_num
  · rw [quotientMatrixOfCoords_two, quotientMatrixOfCoords_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.smul_def, map_ofNat]
    · linear_combination -root_sq
    · linear_combination root_sq
    · ring
    · ring

/-- Squaring at the coordinates of `y E_11`, whose square is `-E_11`. -/
example : (fun o => eval (Pi.single (finProdFinEquiv ((1 : Fin 2), finProdFinEquiv
    ((0 : Fin 2), (0 : Fin 2)))) 1) (matrixSquaringOverFieldExtensions 2 2 ℚ g hdeg hcoeff o)) =
      -Pi.single (finProdFinEquiv ((0 : Fin 2), finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))) 1 := by
  funext o
  have h := eval_diagonalPolynomial (MatrixAlgebrasOverFieldExtensions.basis 2 2 ℚ g hdeg hcoeff)
    (MatrixAlgebrasOverFieldExtensions.basis 2 2 ℚ g hdeg hcoeff)
    (LinearMap.mul ℚ (MatrixAlgebrasOverFieldExtensions 2 ℚ g)) (e 1 0 0) o
  rw [Basis.repr_self, LinearMap.mul_apply', show e 1 0 0 * e 1 0 0 = -e 0 0 0 by
    simp only [e_eq]
    rw [Matrix.single_mul_single_same, ← pow_add]
    simp [root_sq, single_neg_one], map_neg, Basis.repr_self] at h
  simpa [Finsupp.single_eq_pi_single, matrixSquaringOverFieldExtensions] using h

section Determinant

/-- The coordinate of `y^k` in the entry `(i, j)` of the generic `2 × 2` matrix over `ℚ(i)`. -/
noncomputable abbrev v (k i j : Fin 2) : MvPolynomial (Fin (2 * (2 * 2))) ℚ :=
  X (finProdFinEquiv (k, finProdFinEquiv (i, j)))

/-- The determinant of the generic `2 × 2` matrix over `ℚ(i)`, written in the basis `1, y`. -/
theorem det_two_two : (quotientMatrixOfCoords
    (g.map (algebraMap ℚ (MvPolynomial (Fin (2 * (2 * 2))) ℚ))) 2 2 X).det =
    (mapQuotientBasis (MvPolynomial (Fin (2 * (2 * 2))) ℚ) g 2 hdeg hcoeff).equivFun.symm
      ![v 0 0 0 * v 0 1 1 - v 1 0 0 * v 1 1 1 - v 0 0 1 * v 0 1 0 + v 1 0 1 * v 1 1 0,
        v 0 0 0 * v 1 1 1 + v 1 0 0 * v 0 1 1 - v 0 0 1 * v 1 1 0 - v 1 0 1 * v 0 1 0] := by
  have hr : AdjoinRoot.root (g.map (algebraMap ℚ (MvPolynomial (Fin (2 * (2 * 2))) ℚ))) ^ 2 =
      -1 := by
    have h := AdjoinRoot.mk_self (f := g.map (algebraMap ℚ (MvPolynomial (Fin (2 * (2 * 2))) ℚ)))
    rw [show g.map (algebraMap ℚ (MvPolynomial (Fin (2 * (2 * 2))) ℚ)) = Polynomial.X ^ 2 + 1 by
      simp [g]] at h ⊢
    rw [map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
    linear_combination h
  simp only [quotientMatrixOfCoords, Matrix.det_fin_two, Matrix.of_apply, Fin.sum_univ_two,
    Basis.equivFun_symm_apply, mapQuotientBasis, monicQuotientBasis_apply, Algebra.smul_def]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_sub, map_add, map_mul]
  linear_combination (algebraMap _ (AdjoinRoot _) (v 1 0 0) * algebraMap _ _ (v 1 1 1) -
    algebraMap _ _ (v 1 0 1) * algebraMap _ _ (v 1 1 0)) * hr

example : matrixDeterminantOverFieldExtensions 2 2 ℚ g hdeg hcoeff =
    ![v 0 0 0 * v 0 1 1 - v 1 0 0 * v 1 1 1 - v 0 0 1 * v 0 1 0 + v 1 0 1 * v 1 1 0,
      v 0 0 0 * v 1 1 1 + v 1 0 0 * v 0 1 1 - v 0 0 1 * v 1 1 0 - v 1 0 1 * v 0 1 0] := by
  funext k
  rw [matrixDeterminantOverFieldExtensions, quotientDeterminant, det_two_two,
    Basis.equivFun_symm_apply, Basis.repr_sum_self]

end Determinant

section Inverse

variable (F : Type*) [Field F]

/-- The polynomial `y² + 1` over a field `F`. -/
noncomputable abbrev gF : Polynomial F := Polynomial.X ^ 2 + 1

/-- `y² + 1` has degree at most `2` over `F`. -/
theorem hdegF : (gF F).degree ≤ 2 := by
  unfold gF
  compute_degree!

/-- The coefficient of `y²` in `y² + 1` over `F` is `1`. -/
theorem hcoeffF : (gF F).coeff 2 = 1 := by
  simp [gF, Polynomial.coeff_one]

/-- The basis `1, y` of `F(x)[y]/(y² + 1)`. -/
noncomputable abbrev tb := mapQuotientBasis (StraightLine.Division.RatFun (2 * (1 * 1)) F) (gF F) 2
  (hdegF F) (hcoeffF F)

/-- The coordinates `a, b` of the entry `a + by` of the generic `1 × 1` matrix. -/
noncomputable abbrev cv (k : Fin 2) : StraightLine.Division.RatFun (2 * (1 * 1)) F :=
  StraightLine.Division.vars _ F (finProdFinEquiv (k, finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))))

/-- The inverse of `a + by` in `F(x)[y]/(y² + 1)` is `(a - by)/(a² + b²)`. -/
example : (fun k : Fin 2 => matrixInverseOverFieldExtensions 1 2 F (gF F) (hdegF F) (hcoeffF F)
    (finProdFinEquiv (k, finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))))) =
      ![cv F 0 / (cv F 0 ^ 2 + cv F 1 ^ 2), -cv F 1 / (cv F 0 ^ 2 + cv F 1 ^ 2)] := by
  have hN : cv F 0 ^ 2 + cv F 1 ^ 2 ≠ 0 := by
    simp only [cv, StraightLine.Division.vars, ← map_pow, ← map_add]
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    intro h
    have e0 : finProdFinEquiv ((0 : Fin 2), finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) =
        (0 : Fin (2 * (1 * 1))) := by decide
    have e1 : finProdFinEquiv ((1 : Fin 2), finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) ≠
        (0 : Fin (2 * (1 * 1))) := by decide
    have h' := congrArg (MvPolynomial.eval fun i => if i = 0 then (1 : F) else 0) h
    simp only [map_add, map_pow, eval_X, e0, e1, ite_true, ite_false, map_zero] at h'
    simp at h'
  have hr :
      AdjoinRoot.root ((gF F).map (algebraMap F (StraightLine.Division.RatFun (2 * (1 * 1)) F))) ^
      2 = -1 := by
    have h := AdjoinRoot.mk_self
      (f := (gF F).map (algebraMap F (StraightLine.Division.RatFun (2 * (1 * 1)) F)))
    rw [show (gF F).map (algebraMap F (StraightLine.Division.RatFun (2 * (1 * 1)) F)) =
      Polynomial.X ^ 2 + 1 by simp [gF]] at h ⊢
    rw [map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
    linear_combination h
  have hx : (tb F).equivFun.symm ![cv F 0, cv F 1] *
      (tb F).equivFun.symm
        ![cv F 0 / (cv F 0 ^ 2 + cv F 1 ^ 2), -cv F 1 / (cv F 0 ^ 2 + cv F 1 ^ 2)] = 1 := by
    simp only [Basis.equivFun_symm_apply, Fin.sum_univ_two, mapQuotientBasis,
      monicQuotientBasis_apply, Algebra.smul_def, Fin.isValue, Fin.val_zero, pow_zero, mul_one,
      Fin.val_one, pow_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    set A := algebraMap (StraightLine.Division.RatFun (2 * (1 * 1)) F) (AdjoinRoot
      ((gF F).map (algebraMap F (StraightLine.Division.RatFun (2 * (1 * 1)) F))))
    have h1 : A (cv F 0) * A (cv F 0 / (cv F 0 ^ 2 + cv F 1 ^ 2)) -
        A (cv F 1) * A (-cv F 1 / (cv F 0 ^ 2 + cv F 1 ^ 2)) = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, ← map_one A]
      congr 1
      field_simp
      ring
    have h2 : A (cv F 0) * A (-cv F 1 / (cv F 0 ^ 2 + cv F 1 ^ 2)) +
        A (cv F 1) * A (cv F 0 / (cv F 0 ^ 2 + cv F 1 ^ 2)) = 0 := by
      rw [← map_mul, ← map_mul, ← map_add, ← map_zero A]
      congr 1
      field_simp
      ring
    linear_combination h1 + AdjoinRoot.root _ * h2 +
      A (cv F 1) * A (-cv F 1 / (cv F 0 ^ 2 + cv F 1 ^ 2)) * hr
  have hX : (quotientMatrixOfCoords ((gF F).map (algebraMap F
      (StraightLine.Division.RatFun (2 * (1 * 1)) F))) 2 1
        (StraightLine.Division.vars (2 * (1 * 1)) F)) 0 0 =
      (tb F).equivFun.symm ![cv F 0, cv F 1] := by
    simp [quotientMatrixOfCoords, Basis.equivFun_symm_apply, Fin.sum_univ_two, mapQuotientBasis,
      monicQuotientBasis_apply]
  let u :
      (AdjoinRoot ((gF F).map (algebraMap F (StraightLine.Division.RatFun (2 * (1 * 1)) F))))ˣ :=
    ⟨_, _, hx, (mul_comm _ _).trans hx⟩
  have hinv : Ring.inverse ((tb F).equivFun.symm ![cv F 0, cv F 1]) =
      (tb F).equivFun.symm
        ![cv F 0 / (cv F 0 ^ 2 + cv F 1 ^ 2), -cv F 1 / (cv F 0 ^ 2 + cv F 1 ^ 2)] :=
    Ring.inverse_unit u
  funext k
  simp only [matrixInverseOverFieldExtensions, quotientInverse, quotientInverseAt,
    Equiv.symm_apply_apply,
    Matrix.det_fin_one, Matrix.adjugate_fin_one, Matrix.smul_apply, smul_eq_mul]
  erw [hX, hinv]
  have h1 (i j : Fin 1) : (1 : Matrix (Fin 1) (Fin 1) (AdjoinRoot ((gF F).map (algebraMap F
      (StraightLine.Division.RatFun (2 * (1 * 1)) F))))) i j = 1 := by
    rw [Subsingleton.elim i j, Matrix.one_apply_eq]
  erw [h1]
  rw [mul_one ((tb F).equivFun.symm
    ![cv F 0 / (cv F 0 ^ 2 + cv F 1 ^ 2), -cv F 1 / (cv F 0 ^ 2 + cv F 1 ^ 2)])]
  exact congrFun ((tb F).equivFun.apply_symm_apply _) k

end Inverse

end Catalogue.Tests.MatrixAlgebrasOverFieldExtensions
