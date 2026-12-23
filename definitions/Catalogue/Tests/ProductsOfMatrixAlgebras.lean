import Catalogue.ProductsOfMatrixAlgebras

/-! Checks against the records O000106 (Products of matrix algebras), M000305, M000655, M000656,
M000101, M001000, and M001001: products of sample pairs in `M_1(ℤ) × M_2(ℤ)`, which is also
`R^a × M_2(R)^b` for `a = b = 1`, and commutators of a sample pair in `M_3(ℤ) × M_2(ℤ)`, nonzero in
both factors; the coordinates `3, 1, 2, 3, 4` of `(3, ((1, 2), (3, 4)))` and its square
`(9, ((7, 10), (15, 22)))`; the index of a basis element; the dimension `a + 4b`; and simultaneous
products of two pairs of `2 × 2` matrices, of one pair of matrices of side `2²`, and of two pairs of
matrices of side `2²`, with the expected values computed outside Lean. -/

namespace Catalogue.Tests.ProductsOfMatrixAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The pair `(3, ((1, 2), (3, 4)))` in `M_1(ℤ) × M_2(ℤ)`. -/
def x : ProductsOfMatrixAlgebras 2 ![1, 2] ℤ := fun l => match l with
  | 0 => !![3]
  | 1 => !![1, 2; 3, 4]

/-- The pair `(5, ((0, 1), (1, 0)))` in `M_1(ℤ) × M_2(ℤ)`. -/
def y : ProductsOfMatrixAlgebras 2 ![1, 2] ℤ := fun l => match l with
  | 0 => !![5]
  | 1 => !![0, 1; 1, 0]

example : (multiplicationInProductsOfMatrixAlgebras 2 ![1, 2] ℤ x y 0 : Matrix (Fin 1) (Fin 1) ℤ) =
    !![15] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i
  fin_cases j
  decide

example : (multiplicationInProductsOfMatrixAlgebras 2 ![1, 2] ℤ x y 1 : Matrix (Fin 2) (Fin 2) ℤ) =
    !![2, 1; 4, 3] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> decide

example : (commutatorInProductsOfMatrixAlgebras 2 ![1, 2] ℤ x y 1 : Matrix (Fin 2) (Fin 2) ℤ) =
    !![-1, -3; 3, 1] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> decide

/-- The pair `(((2, 3, 5), (7, 11, 13), (17, 19, 23)), ((1, -2), (4, 3)))` in
`M_3(ℤ) × M_2(ℤ)`. -/
def xs : ProductsOfMatrixAlgebras 2 ![3, 2] ℤ := fun l => match l with
  | 0 => !![2, 3, 5; 7, 11, 13; 17, 19, 23]
  | 1 => !![1, -2; 4, 3]

/-- The pair `(((1, 0, 2), (-1, 3, 1), (0, 1, 4)), ((0, 1), (5, -1)))` in `M_3(ℤ) × M_2(ℤ)`. -/
def ys : ProductsOfMatrixAlgebras 2 ![3, 2] ℤ := fun l => match l with
  | 0 => !![1, 0, 2; -1, 3, 1; 0, 1, 4]
  | 1 => !![0, 1; 5, -1]

example : (commutatorInProductsOfMatrixAlgebras 2 ![3, 2] ℤ xs ys 0 : Matrix (Fin 3) (Fin 3) ℤ) =
    !![-37, -27, -24; -40, -3, 20; -77, -7, 40] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> decide

example : (commutatorInProductsOfMatrixAlgebras 2 ![3, 2] ℤ xs ys 1 : Matrix (Fin 2) (Fin 2) ℤ) =
    !![-14, 0; 14, 14] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> decide

/-- The pair `(3, ((1, 2), (3, 4)))` in `R × M_2(R)` for `a = b = 1`. -/
def x' : ProductsOfMatrixAlgebras (1 + 1) (scalarAndTwoByTwoSizes 1 1) ℤ := fun l => match l with
  | 0 => !![3]
  | 1 => !![1, 2; 3, 4]

/-- The pair `(5, ((0, 1), (1, 0)))` in `R × M_2(R)` for `a = b = 1`. -/
def y' : ProductsOfMatrixAlgebras (1 + 1) (scalarAndTwoByTwoSizes 1 1) ℤ := fun l => match l with
  | 0 => !![5]
  | 1 => !![0, 1; 1, 0]

example : (multiplicationInProductsOfScalarAnd2x2MatrixAlgebras 1 1 ℤ x' y' 0 :
    Matrix (Fin 1) (Fin 1) ℤ) = !![15] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i
  fin_cases j
  decide

example : (multiplicationInProductsOfScalarAnd2x2MatrixAlgebras 1 1 ℤ x' y' 1 :
    Matrix (Fin 2) (Fin 2) ℤ) = !![2, 1; 4, 3] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> decide

example : ∑ l, scalarAndTwoByTwoSizes 3 2 l * scalarAndTwoByTwoSizes 3 2 l = 3 + 4 * 2 :=
  sum_scalarAndTwoByTwoSizes 3 2
example : simultaneousMatrixMultiplication ℤ 2 2 ![1, 2, 3, 4, 0, -1, 2, 5]
    ![2, 0, 1, 3, 1, 1, -2, 4] =
    ![4, 6, 10, 12, 2, -4, -8, 22] := by
  decide

example : simultaneousMatrixMultiplicationPowerSide ℤ 1 2 2
    ![1, 2, 0, -1, 3, 0, 1, 2, 0, 1, -2, 1, 2, 1, 1, 0]
    ![1, 0, 2, 1, -1, 1, 0, 3, 2, 2, 1, 0, 0, 1, -1, 1] =
      ![-1, 1, 3, 6, 5, 4, 5, 5, -5, -2, -3, 4, 3, 3, 5, 5] := by
  decide

/-- Two pairs of `4 × 4` matrices, `p = 2`, `n = 2`, `k = 2`, listed matrix by matrix. -/
example : simultaneousMatrixMultiplicationPowerSide ℤ 2 2 2
    ![1, 2, 5, -3, 4, 0, -3, -1, -2, 2, 4, 0, 3, 5, -2, 0,
      -3, 0, 3, 1, -1, 3, -1, -2, -1, 4, -1, -1, -3, -3, 0, 0]
    ![-1, -1, 1, 2, 0, 5, 0, -1, 0, 3, 1, -3, 2, 3, -1, -1,
      1, -2, 2, 1, -3, 2, -2, 1, 2, 1, 4, 2, -1, 4, 4, -1] =
    ![-7, 15, 9, -12, -6, -16, 2, 18, 2, 24, 2, -18, -3, 16, 1, 7,
      2, 13, 10, 2, -10, -1, -20, 2, -14, 5, -18, 2, 6, 0, 0, -6] := by
  decide +kernel

/-! The basis element `E_12` of the second factor (indices from `1`) has the index
`1² + 2 · 0 + 1 = 2`. -/

example : (finSigmaFinEquiv (n := fun l : Fin 2 => ![1, 2] l * ![1, 2] l)
    ⟨1, finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))⟩ : ℕ) = 2 := by
  simp only [finSigmaFinEquiv_apply]
  decide

/-- The coordinates of `x = (3, ((1, 2), (3, 4)))` are `3, 1, 2, 3, 4`. -/
example : List.ofFn ⇑((ProductsOfMatrixAlgebras.basis 2 ![1, 2] ℤ).repr x) = [3, 1, 2, 3, 4] := by
  rw [ProductsOfMatrixAlgebras.basis_repr_eq]
  decide

/-- Squaring at the coordinates of `x` gives those of `(9, ((7, 10), (15, 22)))`. -/
example : List.ofFn (fun o => eval ⇑((ProductsOfMatrixAlgebras.basis 2 ![1, 2] ℤ).repr x)
    (squaringInProductsOfMatrixAlgebras 2 ![1, 2] ℤ o)) = [9, 7, 10, 15, 22] := by
  simp only [squaringInProductsOfMatrixAlgebras, eval_diagonalPolynomial, LinearMap.mul_apply']
  rw [ProductsOfMatrixAlgebras.basis_repr_eq]
  decide

end Catalogue.Tests.ProductsOfMatrixAlgebras
