import Catalogue.Maps.LuFactorization
import Catalogue.Maps.LdlFactorization
import Catalogue.Maps.GramProductOfADenseMatrix
import Catalogue.Maps.GramProductOfAnUpperTriangularMatrix
import Catalogue.Maps.GramProductOfASymmetricMatrix
import Catalogue.Maps.GramProductOfAZeroDiagonalSkewSymmetricMatrix
import Catalogue.Maps.GramProductOfADiagonalPlusSkewMatrix
import Catalogue.Maps.ToeplitzTimesDenseMatrixMultiplication
import Catalogue.Maps.OuterProductAndIndependentInnerProduct
import Catalogue.Maps.MatrixProductsWithARowSwappedFactor

/-! Checks against the records M000213 to M000217 (Gram products), M000218 (Toeplitz times dense
matrix multiplication), M000220 (Outer product and an independent inner product), M000221 (Matrix
products with a row-swapped second factor), M001106 (LU factorization), and M001107 (LDL
factorization). The bilinear and quadratic maps are evaluated at sample inputs with `n = 3`, with
the expected values computed outside Lean from the records' formulas. The factorizations are
compared entry by entry with the records' ratios of minors for `n = 2`, and for `n = 3` at one
entry below the diagonal, where the bordered minor has size two, and at the last diagonal entry,
`u_33 = Δ_3 / Δ_2` and `d_3 = Δ_3 / Δ_2`, stated with the raw indices of the inputs and outputs. -/

namespace Catalogue.Tests.MatrixProducts

open Catalogue OpenTanuki MvPolynomial

example : toeplitzTimesDenseMatrixMultiplication ℤ 3 2 ![2, 3, 5, 7, 11] ![1, -2, 4, 3, -1, 6] =
    ![15, 11, 24, 19, 34, 29] := by
  decide

example : outerProductAndIndependentInnerProduct ℤ 2 3 2 ![2, 3, 5, 7] ![1, -2, 4, 3, -1] =
    ![2, -4, 8, 3, -6, 12, 8] := by
  decide

example : matrixProductsWithARowSwappedFactor ℤ 3 ![1, 2, 3, 4] ![5, 6, 7, 8, 9, 10] =
    ![21, 24, 27, 47, 54, 61, 18, 21, 24, 44, 51, 58] := by
  decide

section Gram

variable {N : ℕ} (x : Fin N → ℤ)

/-- Evaluation commutes with listing the entries on and above the diagonal. -/
theorem eval_upperEntries (n : ℕ) (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin N) ℤ)) (o) :
    eval x (upperEntries n M o) = upperEntries n ((eval x).mapMatrix M) o := rfl

/-- Evaluation commutes with the Gram product. -/
theorem mapMatrix_gram {n m : ℕ} (A : Matrix (Fin n) (Fin m) (MvPolynomial (Fin N) ℤ)) :
    (eval x).mapMatrix (A * A.transpose) =
      A.map (eval x) * (A.map (eval x)).transpose := by
  rw [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.transpose_map]

end Gram

example : (fun o => eval ![2, 3, 5, 7, 11, 13] (gramProductOfADenseMatrix ℤ 3 2 o)) =
    ![13, 31, 61, 74, 146, 290] := by
  simp only [gramProductOfADenseMatrix, eval_upperEntries, mapMatrix_gram, denseOfCoords_map,
    Function.comp_def, eval_X]
  decide

example : (fun o => eval ![2, 3, 5, 7, 11, 13] (gramProductOfAnUpperTriangularMatrix ℤ 3 o)) =
    ![38, 76, 65, 170, 143, 169] := by
  simp only [gramProductOfAnUpperTriangularMatrix, eval_upperEntries, mapMatrix_gram,
    upperOfCoords_map, Function.comp_def, eval_X]
  decide

example : (fun o => eval ![2, 3, 5, 7, 11, 13] (gramProductOfASymmetricMatrix ℤ 3 o)) =
    ![38, 82, 108, 179, 235, 315] := by
  simp only [gramProductOfASymmetricMatrix, eval_upperEntries, mapMatrix_gram,
    symmetricOfCoords_map, Function.comp_def, eval_X]
  decide

example : (fun o => eval ![2, 3, 5] (gramProductOfAZeroDiagonalSkewSymmetricMatrix ℤ 3 o)) =
    ![13, 15, -10, 29, 6, 34] := by
  simp only [gramProductOfAZeroDiagonalSkewSymmetricMatrix, eval_upperEntries, mapMatrix_gram,
    skewOfCoords_map, Function.comp_def, eval_X]
  decide

example : (fun o => eval ![2, 3, 5, 7, 11, 13] (gramProductOfADiagonalPlusSkewMatrix ℤ 3 o)) =
    ![38, 70, 22, 179, 81, 315] := by
  simp only [gramProductOfADiagonalPlusSkewMatrix, eval_upperEntries, mapMatrix_gram,
    diagSkewOfCoords_map, Function.comp_def, eval_X]
  decide

section Factorizations

variable (F : Type*) [Field F]

/-- The entry `x_ij` of the generic `n × n` matrix, the variable with index `n i + j`. -/
noncomputable abbrev x {n : ℕ} (i j : Fin n) : StraightLine.Division.RatFun (n * n) F :=
  StraightLine.Division.vars (n * n) F (finProdFinEquiv (i, j))

example : luFactorization 2 F (finProdFinEquiv (0, 0)) = x F (0 : Fin 2) 0 := by
  simp [luFactorization, vecOfMatrix, borderedMinor, leadingMinor]

example : luFactorization 2 F (finProdFinEquiv (0, 1)) = x F (0 : Fin 2) 1 := by
  simp [luFactorization, vecOfMatrix, borderedMinor, leadingMinor]

example : luFactorization 2 F (finProdFinEquiv (1, 0)) = x F (1 : Fin 2) 0 / x F 0 0 := by
  simp [luFactorization, vecOfMatrix, borderedMinor, leadingMinor]

example : luFactorization 2 F (finProdFinEquiv (1, 1)) =
    (x F (0 : Fin 2) 0 * x F 1 1 - x F 0 1 * x F 1 0) / x F 0 0 := by
  simp [luFactorization, vecOfMatrix, borderedMinor, leadingMinor, Matrix.det_fin_two]

example : luFactorization 3 F (finProdFinEquiv (2, 1)) =
    (x F (0 : Fin 3) 0 * x F 2 1 - x F 0 1 * x F 2 0) /
      (x F (0 : Fin 3) 0 * x F 1 1 - x F 0 1 * x F 1 0) := by
  simp [luFactorization, vecOfMatrix, borderedMinor, leadingMinor, Matrix.det_fin_two]

/-- The variable of index `k` of the LU factorization for `n = 3`, the entry `x_ij` with
`k = 3 i + j`. -/
noncomputable abbrev lx (k : Fin 9) : StraightLine.Division.RatFun (3 * 3) F :=
  StraightLine.Division.vars (3 * 3) F k

/-- The entry `u_33 = Δ_3 / Δ_2` of `U` (rows and columns from `1`), the output of index `8`. -/
example : luFactorization 3 F 8 =
    (lx F 0 * (lx F 4 * lx F 8 - lx F 5 * lx F 7) - lx F 1 * (lx F 3 * lx F 8 - lx F 5 * lx F 6) +
      lx F 2 * (lx F 3 * lx F 7 - lx F 4 * lx F 6)) / (lx F 0 * lx F 4 - lx F 1 * lx F 3) := by
  have hX : (Matrix.of fun i j => StraightLine.Division.vars (3 * 3) F (finProdFinEquiv (i, j))) =
      !![lx F 0, lx F 1, lx F 2; lx F 3, lx F 4, lx F 5; lx F 6, lx F 7, lx F 8] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have e : finProdFinEquiv.symm (8 : Fin (3 * 3)) = ((2 : Fin 3), (2 : Fin 3)) := by decide
  simp only [luFactorization]
  rw [hX]
  simp [vecOfMatrix, e, borderedMinor, leadingMinor, Matrix.det_fin_three, Matrix.det_fin_two]
  ring

/-- The coordinate `s_ij`, `i ≤ j`, of the generic symmetric `n × n` matrix. -/
noncomputable abbrev s {n : ℕ} (i j : Fin n) (h : i ≤ j) :
    StraightLine.Division.RatFun (n * (n + 1) / 2) F :=
  StraightLine.Division.vars (n * (n + 1) / 2) F (upperCoord n i j h)

example : ldlFactorization 2 F (lowerCoord 2 0 0 le_rfl) = s F (0 : Fin 2) 0 le_rfl := by
  simp [ldlFactorization, lowerEntries_lowerCoord, leadingMinor, symmetricOfCoords]

example : ldlFactorization 2 F (lowerCoord 2 1 0 (by decide)) =
    s F (0 : Fin 2) 1 (by decide) / s F 0 0 le_rfl := by
  simp [ldlFactorization, lowerEntries_lowerCoord, leadingMinor, borderedMinor, symmetricOfCoords]

example : ldlFactorization 2 F (lowerCoord 2 1 1 le_rfl) =
    (s F (0 : Fin 2) 0 le_rfl * s F 1 1 le_rfl - s F 0 1 (by decide) * s F 0 1 (by decide)) /
      s F 0 0 le_rfl := by
  simp [ldlFactorization, lowerEntries_lowerCoord, leadingMinor, symmetricOfCoords,
    Matrix.det_fin_two]

example : ldlFactorization 3 F (lowerCoord 3 2 1 (by decide)) =
    (s F (0 : Fin 3) 0 le_rfl * s F 1 2 (by decide) - s F 0 1 (by decide) * s F 0 2 (by decide)) /
      (s F (0 : Fin 3) 0 le_rfl * s F 1 1 le_rfl - s F 0 1 (by decide) * s F 0 1 (by decide)) := by
  simp [ldlFactorization, lowerEntries_lowerCoord, leadingMinor, borderedMinor, symmetricOfCoords,
    Matrix.det_fin_two]

/-- The variable of index `k` of the LDL factorization for `n = 3`, the coordinate `s_ij`, `i ≤ j`,
in the order `s_11, s_12, s_13, s_22, s_23, s_33`. -/
noncomputable abbrev sv (k : Fin 6) : StraightLine.Division.RatFun (3 * (3 + 1) / 2) F :=
  StraightLine.Division.vars _ F k

/-- The entry `d_3 = Δ_3 / Δ_2` of `D`, the output of index `5`. -/
example : ldlFactorization 3 F 5 =
    (sv F 0 * (sv F 3 * sv F 5 - sv F 4 * sv F 4) - sv F 1 * (sv F 1 * sv F 5 - sv F 4 * sv F 2) +
      sv F 2 * (sv F 1 * sv F 4 - sv F 3 * sv F 2)) / (sv F 0 * sv F 3 - sv F 1 * sv F 1) := by
  have hS : symmetricOfCoords 3 (StraightLine.Division.vars (3 * (3 + 1) / 2) F) =
      !![sv F 0, sv F 1, sv F 2; sv F 1, sv F 3, sv F 4; sv F 2, sv F 4, sv F 5] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symmetricOfCoords] <;> congr 1
  have e : (5 : Fin (3 * (3 + 1) / 2)) = lowerCoord 3 2 2 le_rfl := by decide
  conv_lhs => rw [e, ldlFactorization, lowerEntries_lowerCoord, hS]
  simp [leadingMinor, Matrix.det_fin_three, Matrix.det_fin_two]
  ring

end Factorizations

end Catalogue.Tests.MatrixProducts
