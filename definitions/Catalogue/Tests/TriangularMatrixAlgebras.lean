import Catalogue.UpperTriangularMatrixAlgebras
import Catalogue.StrictlyUpperTriangularMatrixAlgebras
import Catalogue.HomogeneousTransformationMatrices

/-! Checks against the records O000101, O000102, O000103, and O000326 and their maps M000300,
M000640, M000641, M000642, M001105, M000301, M000643, M000644, M000302, M000645, M000646, M001117,
M001118, M001119, and M001603: the order of the basis elements, products, commutators, and squares
of sample matrices in `T_3`, `N_4`, `T_{2,1}`, and `T_{2,3}`, where the commutator has nonzero
blocks `A`, `B`, and `C`; the basis, a product, the composition, and the action on a point of
homogeneous transformations; with the expected values computed outside Lean from the records'
formulas. The rational maps are compared with the records' formulas: the inverse of an upper
triangular `2 × 2` matrix and the entry `(1, 3)` of the inverse of a `3 × 3` one, back substitution
for `n = 2`, `p = 1` and for `n = 3`, `p = 2`, and two entries of the inverse of a homogeneous
transformation. The products `E_ij E_kl = δ_jk E_il` of the basis elements are the lemmas
`basis_mul_basis` of the modules. -/

namespace Catalogue.Tests.TriangularMatrixAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-! `T_3(ℤ)`: the basis order, products, squares, and commutators of sample matrices. -/

example : (List.ofFn fun k : Fin 6 => (MatrixShape.upper.positions 3 3).get
    (Fin.cast (MatrixShape.dim_upper 3).symm k)) =
      [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)] := by
  decide

example (R : Type*) [CommRing R] :
    (UpperTriangularMatrixAlgebras.basis 3 R 4 : Matrix (Fin 3) (Fin 3) R) = Matrix.single 1 2 1 :=
  UpperTriangularMatrixAlgebras.basis_apply 3 R 1 2 (by decide)

/-- The upper triangular matrix with the entries `2, 3, 5, 7, 11, 13`. -/
def u : UpperTriangularMatrixAlgebras 3 ℤ :=
  ⟨!![2, 3, 5; 0, 7, 11; 0, 0, 13],
    Matrix.mem_blockTriangularSubalgebra.mpr fun i j h => by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)⟩

/-- The upper triangular matrix with the entries `1, -2, 4, 3, -1, 6`. -/
def v : UpperTriangularMatrixAlgebras 3 ℤ :=
  ⟨!![1, -2, 4; 0, 3, -1; 0, 0, 6],
    Matrix.mem_blockTriangularSubalgebra.mpr fun i j h => by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)⟩

example : (upperTriangularMatrixMultiplication 3 ℤ u v).1 = !![2, 5, 35; 0, 21, 59; 0, 0, 78] := by
  decide

example : (upperTriangularMatrixCommutator 3 ℤ u v).1 = !![0, 16, 0; 0, 0, 39; 0, 0, 0] := by
  decide

example : (fun o => eval ![2, 3, 5, 7, 11, 13] (upperTriangularMatrixSquaring 3 ℤ o)) =
    ![4, 27, 108, 49, 220, 169] := by
  have hu : ![2, 3, 5, 7, 11, 13] = ⇑((UpperTriangularMatrixAlgebras.basis 3 ℤ).repr u) := by
    rw [UpperTriangularMatrixAlgebras.basis_repr_eq]
    decide
  funext o
  rw [hu, upperTriangularMatrixSquaring, eval_diagonalPolynomial,
    UpperTriangularMatrixAlgebras.basis_repr_eq]
  revert o
  decide

/-! `N_4(ℤ)`: the basis order, products, squares, and commutators of sample matrices. -/

example : (List.ofFn fun k : Fin 6 => (MatrixShape.skew.positions 4 4).get
    (Fin.cast (MatrixShape.dim_skew 4).symm k)) =
      [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := by
  decide

/-- The strictly upper triangular matrix with the entries `2, 3, 5, 7, 11, 13`. -/
def n1 : StrictlyUpperTriangularMatrixAlgebras 4 ℤ :=
  ⟨!![0, 2, 3, 5; 0, 0, 7, 11; 0, 0, 0, 13; 0, 0, 0, 0],
    fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)⟩

/-- The strictly upper triangular matrix with the entries `1, -2, 4, 3, -1, 6`. -/
def n2 : StrictlyUpperTriangularMatrixAlgebras 4 ℤ :=
  ⟨!![0, 1, -2, 4; 0, 0, 3, -1; 0, 0, 0, 6; 0, 0, 0, 0],
    fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)⟩

example : (strictlyUpperTriangularMatrixMultiplication 4 ℤ n1 n2).1 =
    !![0, 0, 6, 16; 0, 0, 0, 42; 0, 0, 0, 0; 0, 0, 0, 0] := by
  decide

example : (strictlyUpperTriangularMatrixCommutator 4 ℤ n1 n2).1 =
    !![0, 0, -1, 31; 0, 0, 0, 3; 0, 0, 0, 0; 0, 0, 0, 0] := by
  decide

example : (fun o => eval ![2, 3, 5, 7, 11, 13] (strictlyUpperTriangularMatrixSquaring 4 ℤ o)) =
    ![0, 14, 61, 0, 91, 0] := by
  have hu : ![2, 3, 5, 7, 11, 13] =
      ⇑((StrictlyUpperTriangularMatrixAlgebras.basis 4 ℤ).repr n1) := by
    rw [StrictlyUpperTriangularMatrixAlgebras.basis_repr_eq]
    decide
  funext o
  rw [hu, strictlyUpperTriangularMatrixSquaring, eval_diagonalPolynomial,
    StrictlyUpperTriangularMatrixAlgebras.basis_repr_eq]
  revert o
  decide

/-! `T_{2,1}(ℤ)`: the basis order, products, squares, and commutators of sample matrices. -/

example : (List.ofFn fun k : Fin 7 => (rowMajorPositions 3 3 (twoBlockPattern 2 1)).get
    (Fin.cast (length_twoBlockPositions 2 1).symm k)) =
      [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 2)] := by
  decide

/-- The block upper triangular matrix with the entries `2, 3, 5, 7, 11, 13, 17`. -/
def b1 : TwoBlockUpperTriangularMatrixAlgebras 2 1 ℤ :=
  ⟨!![2, 3, 5; 7, 11, 13; 0, 0, 17], Matrix.mem_blockTriangularSubalgebra.mpr fun i j h => by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)⟩

/-- The block upper triangular matrix with the entries `1, -2, 4, 3, -1, 6, 2`. -/
def b2 : TwoBlockUpperTriangularMatrixAlgebras 2 1 ℤ :=
  ⟨!![1, -2, 4; 3, -1, 6; 0, 0, 2], Matrix.mem_blockTriangularSubalgebra.mpr fun i j h => by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)⟩

example : (twoBlockUpperTriangularMatrixMultiplication 2 1 ℤ b1 b2).1 =
    !![11, -7, 36; 40, -25, 120; 0, 0, 34] := by
  decide

example : (twoBlockUpperTriangularMatrixCommutator 2 1 ℤ b1 b2).1 =
    !![23, 12, -11; 41, -23, 16; 0, 0, 0] := by
  decide

example :
    (fun o => eval ![2, 3, 5, 7, 11, 13, 17] (twoBlockUpperTriangularMatrixSquaring 2 1 ℤ o)) =
    ![25, 39, 134, 91, 142, 399, 289] := by
  have hu : ![2, 3, 5, 7, 11, 13, 17] =
      ⇑((TwoBlockUpperTriangularMatrixAlgebras.basis 2 1 ℤ).repr b1) := by
    rw [TwoBlockUpperTriangularMatrixAlgebras.basis_repr_eq]
    decide
  funext o
  rw [hu, twoBlockUpperTriangularMatrixSquaring, eval_diagonalPolynomial,
    TwoBlockUpperTriangularMatrixAlgebras.basis_repr_eq]
  revert o
  decide

/-! `T_{2,3}(ℤ)`: the basis order, a product, and a commutator with nonzero blocks `A`, `B`, and
`C`. -/

example : (List.ofFn fun k : Fin 19 => (rowMajorPositions 5 5 (twoBlockPattern 2 3)).get
    (Fin.cast (length_twoBlockPositions 2 3).symm k)) =
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (2, 2),
        (2, 3), (2, 4), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (4, 4)] := by
  decide

/-- A block upper triangular matrix with blocks of sizes `2` and `3`. -/
def c1 : TwoBlockUpperTriangularMatrixAlgebras 2 3 ℤ :=
  ⟨!![2, 3, 5, 7, 11; 13, 17, 19, 23, 29; 0, 0, 31, 37, 41; 0, 0, 43, 47, 53; 0, 0, 59, 61, 67],
    Matrix.mem_blockTriangularSubalgebra.mpr fun i j h => by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)⟩

/-- A second block upper triangular matrix with blocks of sizes `2` and `3`. -/
def c2 : TwoBlockUpperTriangularMatrixAlgebras 2 3 ℤ :=
  ⟨!![1, -2, 4, 3, -1; 6, 2, 5, -3, 7; 0, 0, 1, 2, -2; 0, 0, 3, -1, 4; 0, 0, 2, 5, 1],
    Matrix.mem_blockTriangularSubalgebra.mpr fun i j h => by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)⟩

example : (twoBlockUpperTriangularMatrixMultiplication 2 3 ℤ c1 c2).1 =
    !![20, 2, 71, 55, 48; 115, 8, 283, 148, 189; 0, 0, 224, 230, 127; 0, 0, 290, 304, 155;
      0, 0, 376, 392, 193] := by
  decide

example : (twoBlockUpperTriangularMatrixCommutator 2 3 ℤ c1 c2).1 =
    !![44, 33, -90, -134, -161; 77, -44, -224, -411, -450; 0, 0, 225, 221, 114;
      0, 0, 4, -4, -183; 0, 0, 40, 22, -221] := by
  decide

/-! `T_{3,1}(ℤ)`: the basis, a product, the composition, and the image of a point. -/

example : (List.ofFn fun k : Fin 13 => (rowMajorPositions 4 4 (twoBlockPattern 3 1)).get
    (Fin.cast (length_twoBlockPositions 3 1).symm k)) =
      [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2),
        (2, 3), (3, 3)] := by
  decide

/-- The basis element of index `7` (from `0`) is `E_24` (rows and columns from `1`). -/
example : (HomogeneousTransformationMatrices.basis ℤ 7 : Matrix (Fin 4) (Fin 4) ℤ) =
    Matrix.single 1 3 1 := by
  rw [HomogeneousTransformationMatrices.basis, Basis.reindex_apply,
    show (finCongr (by norm_num : 3 ^ 2 + 3 * 1 + 1 ^ 2 = 13)).symm 7 =
      twoBlockCoord 3 1 1 3 (Or.inl (by decide)) by decide,
    TwoBlockUpperTriangularMatrixAlgebras.basis_apply]

/-- The transformation `((A, t), (0, 3))` with `A` and `t` holding `1, …, 12` in rows. -/
def h1 : HomogeneousTransformationMatrices ℤ :=
  ⟨!![1, 2, 3, 4; 5, 6, 7, 8; 9, 10, 11, 12; 0, 0, 0, 3],
    Matrix.mem_blockTriangularSubalgebra.mpr fun i j h => by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)⟩

/-- The transformation `((A', t'), (0, -2))`. -/
def h2 : HomogeneousTransformationMatrices ℤ :=
  ⟨!![2, 0, 1, -1; 1, 3, 0, 2; 0, 1, 1, 5; 0, 0, 0, -2],
    Matrix.mem_blockTriangularSubalgebra.mpr fun i j h => by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)⟩

/-- The coordinates of `h1` are its entries outside the lower left block, in rows. -/
example : ⇑((HomogeneousTransformationMatrices.basis ℤ).repr h1) =
    ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 3] := by
  funext k
  rw [HomogeneousTransformationMatrices.basis, Basis.repr_reindex_apply,
    TwoBlockUpperTriangularMatrixAlgebras.basis_repr_eq]
  revert k
  decide

/-- The product `((A A', A t' + c' t), (0, c c'))`. -/
example : (homogeneousTransformationMultiplication ℤ h1 h2).1 =
    !![4, 9, 4, 10; 16, 25, 12, 26; 28, 41, 20, 42; 0, 0, 0, -6] := by
  decide
example : (fun o =>
    eval ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 2, 0, 1, -1, 1, 3, 0, 2, 0, 1, 1, 5]
      (homogeneousTransformationComposition ℤ o)) =
        ![4, 9, 4, 22, 16, 25, 12, 50, 28, 41, 20, 78] := by
  funext o
  simp only [homogeneousTransformationComposition, vecOfMatrix, Matrix.mul_apply, map_sum, map_mul,
    homogeneousMatrix, Matrix.of_apply, apply_dite (eval _), apply_ite (eval _), map_one,
    map_zero, eval_X]
  revert o
  decide

example : (fun i => eval ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 1, -2, 3]
    (homogeneousTransformationPointAction ℤ i)) = ![10, 22, 34] := by
  simp only [homogeneousTransformationPointAction, map_add, map_sum, map_mul, eval_X]
  decide

section Rational

variable (F : Type*) [Field F]

/-- The coordinate `u_ij`, `i ≤ j`, of the generic upper triangular `n × n` matrix. -/
noncomputable abbrev uu {n : ℕ} (i j : Fin n) (h : i ≤ j) :
    StraightLine.Division.RatFun (n * (n + 1) / 2) F :=
  StraightLine.Division.vars (n * (n + 1) / 2) F (upperCoord n i j h)

example : upperTriangularMatrixInverse 2 F (upperCoord 2 0 1 (by decide)) =
    (uu F (0 : Fin 2) 0 le_rfl * uu F 1 1 le_rfl)⁻¹ * -uu F 0 1 (by decide) := by
  simp [upperTriangularMatrixInverse, upperEntries_upperCoord, upperOfCoords, Matrix.det_fin_two,
    Matrix.adjugate_fin_two]

example : upperTriangularMatrixInverse 2 F (upperCoord 2 1 1 le_rfl) =
    (uu F (0 : Fin 2) 0 le_rfl * uu F 1 1 le_rfl)⁻¹ * uu F 0 0 le_rfl := by
  simp [upperTriangularMatrixInverse, upperEntries_upperCoord, upperOfCoords, Matrix.det_fin_two,
    Matrix.adjugate_fin_two]

/-- The upper triangular `3 × 3` matrix with the coordinates `x 0, …, x 5`, in rows. -/
theorem upperOfCoords_three {A : Type*} [CommRing A] (x : Fin 6 → A) :
    upperOfCoords 3 x = !![x 0, x 1, x 2; 0, x 3, x 4; 0, 0, x 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperOfCoords] <;> congr 1

/-- The entry `(1, 3)` of the inverse of an upper triangular `3 × 3` matrix (rows and columns from
`1`), the coordinate of index `2`, is `(u_12 u_23 - u_13 u_22) / (u_11 u_22 u_33)`, with the
coordinates `u_11, u_12, u_13, u_22, u_23, u_33` of indices `0, …, 5`. -/
example : upperTriangularMatrixInverse 3 F 2 =
    (StraightLine.Division.vars 6 F 1 * StraightLine.Division.vars 6 F 4 -
      StraightLine.Division.vars 6 F 2 * StraightLine.Division.vars 6 F 3) /
    (StraightLine.Division.vars 6 F 0 * StraightLine.Division.vars 6 F 3 *
      StraightLine.Division.vars 6 F 5) := by
  have e : (2 : Fin (3 * (3 + 1) / 2)) = upperCoord 3 0 2 (by decide) := by decide
  conv_lhs => rw [e, upperTriangularMatrixInverse, upperEntries_upperCoord, upperOfCoords_three]
  simp [Matrix.det_fin_three, Matrix.adjugate_fin_three]
  ring

/-- The coordinate `u_ij` of `U` among the variables of the triangular solve for `n = 2` and
`p = 1`. -/
noncomputable abbrev su (i j : Fin 2) (h : i ≤ j) : StraightLine.Division.RatFun (3 + 2) F :=
  StraightLine.Division.vars _ F (Fin.castAdd (2 * 1) (upperCoord 2 i j h))

/-- The entry `b_k` of `B` among the variables of the triangular solve for `n = 2` and `p = 1`. -/
noncomputable abbrev sb (k : Fin 2) : StraightLine.Division.RatFun (3 + 2) F :=
  StraightLine.Division.vars _ F (Fin.natAdd (2 * (2 + 1) / 2) (finProdFinEquiv (k, (0 : Fin 1))))

/-- Back substitution from the last row: `x_2 = u_22⁻¹ b_2` (rows counted from `1`). -/
example : triangularSolve 2 1 F (finProdFinEquiv (1, 0)) = (su F 1 1 le_rfl)⁻¹ * sb F 1 := by
  have h0 := StraightLine.Division.vars_ne_zero (n := 5) (F := F)
    (Fin.castAdd (2 * 1) (upperCoord 2 0 0 le_rfl))
  simp [triangularSolve, vecOfMatrix, upperOfCoords, denseOfCoords, Matrix.inv_def,
    Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.vecHead, Matrix.vecTail]
  field_simp
  simp

/-- Back substitution: `x_1 = u_11⁻¹ (b_1 - u_12 x_2)` (rows counted from `1`). -/
example : triangularSolve 2 1 F (finProdFinEquiv (0, 0)) =
    (su F 0 0 le_rfl)⁻¹ * (sb F 0 - su F 0 1 (by decide) * ((su F 1 1 le_rfl)⁻¹ * sb F 1)) := by
  have h1 := StraightLine.Division.vars_ne_zero (n := 5) (F := F)
    (Fin.castAdd (2 * 1) (upperCoord 2 1 1 le_rfl))
  simp [triangularSolve, vecOfMatrix, upperOfCoords, denseOfCoords, Matrix.inv_def,
    Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.vecHead, Matrix.vecTail]
  field_simp
  ring

/-- The variable `X k` of the triangular solve for `n = 3` and `p = 2`: the coordinates
`u_11, u_12, u_13, u_22, u_23, u_33` of `U` for `k = 0, …, 5` and the entries
`b_11, b_12, b_21, b_22, b_31, b_32` of `B` for `k = 6, …, 11`. -/
noncomputable abbrev tx (k : Fin 12) : StraightLine.Division.RatFun (3 * (3 + 1) / 2 + 3 * 2) F :=
  StraightLine.Division.vars _ F k

/-- The matrix `B` of the triangular solve for `n = 3` and `p = 2`. -/
theorem triangularSolve_B : (denseOfCoords 3 2 fun b => tx F (Fin.natAdd (3 * (3 + 1) / 2) b)) =
    !![tx F 6, tx F 7; tx F 8, tx F 9; tx F 10, tx F 11] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The matrix `U` of the triangular solve for `n = 3` and `p = 2`. -/
theorem triangularSolve_U : (upperOfCoords 3 fun a => tx F (Fin.castAdd (3 * 2) a)) =
    !![tx F 0, tx F 1, tx F 2; 0, tx F 3, tx F 4; 0, 0, tx F 5] := by
  rw [upperOfCoords_three]
  rfl

/-- The output of index `3` is `x_22 = (b_22 - u_23 x_32) / u_22` with `x_32 = b_32 / u_33` (rows
and columns from `1`), in the second column of `B`. -/
example : triangularSolve 3 2 F 3 = (tx F 9 - tx F 4 * (tx F 11 / tx F 5)) / tx F 3 := by
  have e : finProdFinEquiv.symm (3 : Fin (3 * 2)) = ((1 : Fin 3), (1 : Fin 2)) := by decide
  have h0 : tx F 0 ≠ 0 := StraightLine.Division.vars_ne_zero _
  have h3 : tx F 3 ≠ 0 := StraightLine.Division.vars_ne_zero _
  have h5 : tx F 5 ≠ 0 := StraightLine.Division.vars_ne_zero _
  simp only [triangularSolve]
  rw [triangularSolve_B, triangularSolve_U]
  simp [vecOfMatrix, e, Matrix.inv_def, Matrix.det_fin_three, Matrix.adjugate_fin_three,
    Matrix.mul_apply, Fin.sum_univ_three]
  field_simp
  ring

/-- The output of index `0` is `x_11 = (b_11 - u_12 x_21 - u_13 x_31) / u_11` with
`x_21 = (b_21 - u_23 x_31) / u_22` and `x_31 = b_31 / u_33`, in the first column of `B`. -/
example : triangularSolve 3 2 F 0 =
    (tx F 6 - tx F 1 * ((tx F 8 - tx F 4 * (tx F 10 / tx F 5)) / tx F 3) -
      tx F 2 * (tx F 10 / tx F 5)) / tx F 0 := by
  have e : finProdFinEquiv.symm (0 : Fin (3 * 2)) = ((0 : Fin 3), (0 : Fin 2)) := by decide
  have h0 : tx F 0 ≠ 0 := StraightLine.Division.vars_ne_zero _
  have h3 : tx F 3 ≠ 0 := StraightLine.Division.vars_ne_zero _
  have h5 : tx F 5 ≠ 0 := StraightLine.Division.vars_ne_zero _
  simp only [triangularSolve]
  rw [triangularSolve_B, triangularSolve_U]
  simp [vecOfMatrix, e, Matrix.inv_def, Matrix.det_fin_three, Matrix.adjugate_fin_three,
    Matrix.mul_apply, Fin.sum_univ_three]
  field_simp
  ring

/-- The entry `a_ij` of the linear part of a generic transformation (from `0`). -/
noncomputable abbrev ha (i : Fin 3) (j : Fin 4) : StraightLine.Division.RatFun 12 F :=
  StraightLine.Division.vars 12 F (finProdFinEquiv (i, j))

/-- The determinant of the linear part of a generic transformation, expanded along the first row. -/
noncomputable abbrev hdet : StraightLine.Division.RatFun 12 F :=
  ha F 0 0 * (ha F 1 1 * ha F 2 2 - ha F 1 2 * ha F 2 1) -
    ha F 0 1 * (ha F 1 0 * ha F 2 2 - ha F 1 2 * ha F 2 0) +
      ha F 0 2 * (ha F 1 0 * ha F 2 1 - ha F 1 1 * ha F 2 0)

example : homogeneousTransformationInverse F (finProdFinEquiv ((0 : Fin 3), (0 : Fin 4))) =
    (hdet F)⁻¹ * (ha F 1 1 * ha F 2 2 - ha F 1 2 * ha F 2 1) := by
  simp [homogeneousTransformationInverse, vecOfMatrix, Matrix.det_fin_three,
    Matrix.adjugate_fin_three, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  ring

/-- The last entry of the translation `t' = -A⁻¹ t`, with the third row of `adj(A)`. -/
example : homogeneousTransformationInverse F (finProdFinEquiv ((2 : Fin 3), (3 : Fin 4))) =
    -((hdet F)⁻¹ * ((ha F 1 0 * ha F 2 1 - ha F 1 1 * ha F 2 0) * ha F 0 3 +
      (ha F 0 1 * ha F 2 0 - ha F 0 0 * ha F 2 1) * ha F 1 3 +
        (ha F 0 0 * ha F 1 1 - ha F 0 1 * ha F 1 0) * ha F 2 3)) := by
  simp [homogeneousTransformationInverse, vecOfMatrix, Matrix.det_fin_three,
    Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

end Rational

end Catalogue.Tests.TriangularMatrixAlgebras
