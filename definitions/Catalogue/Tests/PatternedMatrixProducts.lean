import Catalogue.Maps.MatrixWeightedOneLayerBoundary
import Catalogue.Maps.BandMatrixMultiplication
import Catalogue.Maps.TridiagonalMatrixMultiplication
import Catalogue.Maps.MatrixMultiplicationWithFixedSparsityPatterns
import Catalogue.Maps.Permanent3Polarization
import Catalogue.Maps.DisplacementStructuredMatrixTimesDenseMatrix
import Catalogue.Maps.MultilevelStructuredMatrixVectorProduct

/-! Checks against the records M000102 (One-layer boundary of matrix multiplication), M000103
(Matrix-weighted one-layer boundary), M001109 (Band matrix multiplication), M001111 (Tridiagonal
matrix multiplication), M000222 (Matrix multiplication with fixed sparsity patterns), M000111
(Polarization of the 3×3 permanent), M000223 (Product of a displacement-structured matrix and a
dense matrix), and M000109 (Multilevel structured matrix-vector product). The expected values are
computed outside Lean from the records' formulas: the boundaries for `a = b = c = 2` with `λ = 5`,
the weighted one also with weights other than the identity; bands with different bandwidths for
`n = 4`; a pattern whose output support has entries with one and with two terms; the polarization,
also with its inputs exchanged; a Sylvester and a Stein operator with explicit inverses, for
`n = 2`, `α = 2`, and `p = 3`; and two levels of sizes `3` and `2` with `2` and `3` spanning
matrices. -/

namespace Catalogue.Tests.PatternedMatrixProducts

open Catalogue OpenTanuki

example : matrixMultiplicationOneLayerBoundary ℤ 2 2 2 5 ![2, 3, 5, 7, 11, 13, 17, 19, 23]
    ![1, -2, 4, 3, -1, 6, 2, 5, -3] = ![10, 25, 11, 26, 65, 55, 120, 62, -163] := by
  decide

example : matrixWeightedOneLayerBoundary ℤ 2 2 2 1 1 1 5 ![2, 3, 5, 7, 11, 13, 17, 19, 23]
    ![1, -2, 4, 3, -1, 6, 2, 5, -3] = ![10, 25, 11, 26, 65, 55, 120, 62, -163] := by
  decide

example : matrixWeightedOneLayerBoundary ℤ 2 2 2 !![1, 2; 0, 3] !![2, -1; 1, 1] !![0, 1; 4, 2] 5
    ![2, 3, 5, 7, 11, 13, 17, 19, 23] ![1, -2, 4, 3, -1, 6, 2, 5, -3] =
      ![10, 25, 11, 26, 65, -53, 189, 361, -69] := by
  decide

example : List.ofFn (bandMatrixMultiplication ℤ 4 1 0 1 2 ![2, 3, 4, 5, 6, 7, 8]
    ![1, -2, 4, 3, -1, 6, 2, 5, -3, 7, 1, 2]) =
      [2, -4, 8, 15, -10, 36, 8, 15, 25, 12, 52, 35, -13, 65] := by
  decide

example : (bandPositions 4 (min (1 + 1) (4 - 1)) (min (1 + 1) (4 - 1))).length = 5 * 4 - 6 := by
  decide

example : List.ofFn (tridiagonalMatrixMultiplication ℤ 4 ![2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    ![1, -2, 4, 3, -1, 6, 2, 5, -3, 7]) =
      [14, 5, -3, 33, 77, 15, 55, 52, 141, -36, 218, 138, -41, 318] := by
  decide

example : sparsityOutputPositions (a := 2) (b := 3) (c := 2) {(0, 0), (0, 2), (1, 1)}
    {(0, 1), (1, 0), (2, 1)} = [(0, 1), (1, 0)] := by
  decide

example : List.ofFn (matrixMultiplicationWithFixedSparsityPatterns ℤ 2 3 2 {(0, 0), (0, 2), (1, 1)}
    {(0, 1), (1, 0), (2, 1)} ![2, 3, 5] ![7, 11, 13]) = [53, 55] := by
  decide

example : permanent3Polarization ℤ ![2, 3, 5, 7, 11, 13, 17, 19, 23]
    ![1, -2, 4, 3, -1, 6, 2, 5, -3] = ![123, 176, 97, 46, 95, 1, 31, 68, 4] := by
  decide

example : permanent3Polarization ℤ ![1, -2, 4, 3, -1, 6, 2, 5, -3]
    ![2, 3, 5, 7, 11, 13, 17, 19, 23] = ![123, 176, 97, 46, 95, 1, 31, 68, 4] := by
  decide

/-- The spanning matrices of the two levels: two of size `3` and three of size `2`. -/
def mlB : (j : Fin 2) → Fin (![2, 3] j) → Matrix (Fin (![3, 2] j)) (Fin (![3, 2] j)) ℤ
  | 0 => ![!![1, 2, 0; 0, 1, 3; 1, 0, 1], !![0, 1, 0; 1, 0, 1; 2, 0, 0]]
  | 1 => ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, 2; 0, 3]]

/-- The coefficients are indexed by `(r_1, r_2)` in lexicographic order, `3 r_1 + r_2`; the
colexicographic order would give `100, 74, 12, 44, -26, -62`. -/
example : List.ofFn (multilevelStructuredMatrixVectorProduct ℤ 2 ![3, 2] ![2, 3] mlB
    ![2, 5, -1, 3, 1, 4] ![1, -2, 4, 3, -1, 2]) = [76, 90, 28, -4, -22, -58] := by
  decide

/-- The inverse of the Sylvester operator `A ↦ MA - AN` with `M = diag(1, 2)` and `N = diag(3, 5)`,
which divides the entry `(i, j)` by `m_i - n_j`. -/
def sylvesterInverse : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ where
  toFun A := Matrix.of fun i j => A i j / (![1, 2] i - ![3, 5] j)
  map_add' A B := by
    ext i j
    simp [add_div]
  map_smul' c A := by
    ext i j
    simp [mul_div_assoc]

/-- The Sylvester operator with `M = diag(1, 2)` and `N = diag(3, 5)`, invertible because no `m_i`
equals an `n_j`. -/
def sylvesterExample : Matrix (Fin 2) (Fin 2) ℚ ≃ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  LinearEquiv.ofLinearMap
    (sylvesterDisplacement ℚ (Matrix.diagonal ![1, 2]) (Matrix.diagonal ![3, 5])) sylvesterInverse
    (LinearMap.ext fun A => by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sylvesterDisplacement, sylvesterInverse, Matrix.mul_apply, Matrix.diagonal] <;>
        ring)
    (LinearMap.ext fun A => by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sylvesterDisplacement, sylvesterInverse, Matrix.mul_apply, Matrix.diagonal] <;>
        ring)

/-- The nilpotent matrix `M = ((0, 1), (0, 0))` of the Stein operator. -/
def steinM : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]

/-- The matrix `N = ((2, 1), (3, 4))` of the Stein operator. -/
def steinN : Matrix (Fin 2) (Fin 2) ℚ := !![2, 1; 3, 4]

/-- The inverse `C ↦ C + MCN` of the Stein operator `A ↦ A - MAN`, which holds since `M² = 0`. -/
def steinInverse : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  LinearMap.id + ((mulLinearMap ℚ).flip steinN).comp (mulLinearMap ℚ steinM)

/-- `M² = 0`. -/
theorem steinM_mul_self : steinM * steinM = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [steinM, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Stein operator `A ↦ A - MAN`, invertible with the inverse `C ↦ C + MCN`. -/
def steinExample : Matrix (Fin 2) (Fin 2) ℚ ≃ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  LinearEquiv.ofLinearMap (steinDisplacement ℚ steinM steinN) steinInverse
    (LinearMap.ext fun A => by
      simp [steinDisplacement, steinInverse, Matrix.mul_add, ← Matrix.mul_assoc,
        steinM_mul_self])
    (LinearMap.ext fun A => by
      simp [steinDisplacement, steinInverse, Matrix.mul_sub, ← Matrix.mul_assoc,
        steinM_mul_self])

/-- The `2 × 2` matrix with the entries `a, b, c, d` in row-major order. -/
theorem denseOfCoords_two_two (a b c d : ℚ) :
    denseOfCoords 2 2 ![a, b, c, d] = !![a, b; c, d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The `2 × 3` matrix with the entries `a, …, f` in row-major order. -/
theorem denseOfCoords_two_three (a b c d e f : ℚ) :
    denseOfCoords 2 3 ![a, b, c, d, e, f] = !![a, b, c; d, e, f] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The entries of a `2 × 3` matrix in row-major order. -/
theorem vecOfMatrix_two_three (M : Matrix (Fin 2) (Fin 3) ℚ) :
    vecOfMatrix M = ![M 0 0, M 0 1, M 0 2, M 1 0, M 1 1, M 1 2] := by
  funext o
  fin_cases o <;> rfl

/-- With the Sylvester operator, `G = ((1, 2), (3, -1))`, `H = ((2, 1), (1, 4))`, and
`B = ((1, 0, 2), (-1, 3, 1))`: `GHᵀ = ((4, 9), (5, -1))`, `A = ((-2, -9/4), (-5, 1/3))`. -/
example : displacementStructuredMatrixTimesDenseMatrix ℚ 2 2 3 sylvesterExample ![1, 2, 3, -1]
    ![2, 1, 1, 4] ![1, 0, 2, -1, 3, 1] = ![1 / 4, -27 / 4, -25 / 4, -16 / 3, 1, -29 / 3] := by
  rw [displacementStructuredMatrixTimesDenseMatrix_apply, denseOfCoords_two_two,
    denseOfCoords_two_two, denseOfCoords_two_three, vecOfMatrix_two_three]
  simp [sylvesterExample, sylvesterInverse, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul,
    dotProduct]
  norm_num

/-- With the Stein operator and the same `G`, `H`, and `B`:
`A = GHᵀ + M GHᵀ N = ((11, 10), (5, -1))`. -/
example : displacementStructuredMatrixTimesDenseMatrix ℚ 2 2 3 steinExample ![1, 2, 3, -1]
    ![2, 1, 1, 4] ![1, 0, 2, -1, 3, 1] = ![1, 30, 32, 6, -3, 9] := by
  rw [displacementStructuredMatrixTimesDenseMatrix_apply, denseOfCoords_two_two,
    denseOfCoords_two_two, denseOfCoords_two_three, vecOfMatrix_two_three]
  simp [steinExample, steinInverse, steinM, steinN, Matrix.mul_apply, Fin.sum_univ_succ,
    Matrix.vecMul, dotProduct]
  norm_num

end Catalogue.Tests.PatternedMatrixProducts
