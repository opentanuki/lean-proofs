import Catalogue.MatrixAlgebras

/-! Checks of the matrix algebra definitions against the records O000100, M000100, M000638, and
M000639: the order of the basis of matrix units, the products `E_ij E_kl = δ_jk E_il` for
`n = 2`, a rectangular product, determinants, and the inverse of a `2 × 2` matrix, with values
computed outside Lean. -/

namespace Catalogue.Tests.MatrixAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-! The basis `E_11, E_12, E_21, E_22` of `M_2(R)`, ordered by rows. -/

example (R : Type*) [CommRing R] : MatrixAlgebras.basis 2 R 0 = Matrix.single 0 0 1 :=
  MatrixAlgebras.basis_apply 2 R 0 0

example (R : Type*) [CommRing R] : MatrixAlgebras.basis 2 R 1 = Matrix.single 0 1 1 :=
  MatrixAlgebras.basis_apply 2 R 0 1

example (R : Type*) [CommRing R] : MatrixAlgebras.basis 2 R 2 = Matrix.single 1 0 1 :=
  MatrixAlgebras.basis_apply 2 R 1 0

example (R : Type*) [CommRing R] : MatrixAlgebras.basis 2 R 3 = Matrix.single 1 1 1 :=
  MatrixAlgebras.basis_apply 2 R 1 1

/-! The products `E_ij E_kl = δ_jk E_il` of the basis elements of `M_2(R)`. -/

example (R : Type*) [CommRing R] :
    MatrixAlgebras.basis 2 R 0 * MatrixAlgebras.basis 2 R 0 = MatrixAlgebras.basis 2 R 0 := by
  rw [show MatrixAlgebras.basis 2 R 0 = Matrix.single 0 0 1 from
      MatrixAlgebras.basis_apply 2 R 0 0]
  ext p r
  fin_cases p <;> fin_cases r <;> simp [Matrix.mul_apply, Matrix.single_apply]

example (R : Type*) [CommRing R] :
    MatrixAlgebras.basis 2 R 0 * MatrixAlgebras.basis 2 R 1 = MatrixAlgebras.basis 2 R 1 := by
  rw [show MatrixAlgebras.basis 2 R 0 = Matrix.single 0 0 1 from
      MatrixAlgebras.basis_apply 2 R 0 0,
    show MatrixAlgebras.basis 2 R 1 = Matrix.single 0 1 1 from
      MatrixAlgebras.basis_apply 2 R 0 1]
  ext p r
  fin_cases p <;> fin_cases r <;> simp [Matrix.mul_apply, Matrix.single_apply]

example (R : Type*) [CommRing R] :
    MatrixAlgebras.basis 2 R 0 * MatrixAlgebras.basis 2 R 2 = 0 := by
  rw [show MatrixAlgebras.basis 2 R 0 = Matrix.single 0 0 1 from
      MatrixAlgebras.basis_apply 2 R 0 0,
    show MatrixAlgebras.basis 2 R 2 = Matrix.single 1 0 1 from
      MatrixAlgebras.basis_apply 2 R 1 0]
  ext p r
  fin_cases p <;> fin_cases r <;> simp [Matrix.mul_apply, Matrix.single_apply]

example (R : Type*) [CommRing R] :
    MatrixAlgebras.basis 2 R 0 * MatrixAlgebras.basis 2 R 3 = 0 := by
  rw [show MatrixAlgebras.basis 2 R 0 = Matrix.single 0 0 1 from
      MatrixAlgebras.basis_apply 2 R 0 0,
    show MatrixAlgebras.basis 2 R 3 = Matrix.single 1 1 1 from
      MatrixAlgebras.basis_apply 2 R 1 1]
  ext p r
  fin_cases p <;> fin_cases r <;> simp [Matrix.mul_apply, Matrix.single_apply]

example (R : Type*) [CommRing R] :
    MatrixAlgebras.basis 2 R 1 * MatrixAlgebras.basis 2 R 0 = 0 := by
  rw [show MatrixAlgebras.basis 2 R 1 = Matrix.single 0 1 1 from
      MatrixAlgebras.basis_apply 2 R 0 1,
    show MatrixAlgebras.basis 2 R 0 = Matrix.single 0 0 1 from
      MatrixAlgebras.basis_apply 2 R 0 0]
  ext p r
  fin_cases p <;> fin_cases r <;> simp [Matrix.mul_apply, Matrix.single_apply]

example (R : Type*) [CommRing R] :
    MatrixAlgebras.basis 2 R 1 * MatrixAlgebras.basis 2 R 1 = 0 := by
  rw [show MatrixAlgebras.basis 2 R 1 = Matrix.single 0 1 1 from
      MatrixAlgebras.basis_apply 2 R 0 1]
  ext p r
  fin_cases p <;> fin_cases r <;> simp [Matrix.mul_apply, Matrix.single_apply]

example (R : Type*) [CommRing R] :
    MatrixAlgebras.basis 2 R 1 * MatrixAlgebras.basis 2 R 2 = MatrixAlgebras.basis 2 R 0 := by
  rw [show MatrixAlgebras.basis 2 R 1 = Matrix.single 0 1 1 from
      MatrixAlgebras.basis_apply 2 R 0 1,
    show MatrixAlgebras.basis 2 R 2 = Matrix.single 1 0 1 from
      MatrixAlgebras.basis_apply 2 R 1 0,
    show MatrixAlgebras.basis 2 R 0 = Matrix.single 0 0 1 from
      MatrixAlgebras.basis_apply 2 R 0 0]
  ext p r
  fin_cases p <;> fin_cases r <;> simp [Matrix.mul_apply, Matrix.single_apply]

example (R : Type*) [CommRing R] :
    MatrixAlgebras.basis 2 R 1 * MatrixAlgebras.basis 2 R 3 = MatrixAlgebras.basis 2 R 1 := by
  rw [show MatrixAlgebras.basis 2 R 1 = Matrix.single 0 1 1 from
      MatrixAlgebras.basis_apply 2 R 0 1,
    show MatrixAlgebras.basis 2 R 3 = Matrix.single 1 1 1 from
      MatrixAlgebras.basis_apply 2 R 1 1]
  ext p r
  fin_cases p <;> fin_cases r <;> simp [Matrix.mul_apply, Matrix.single_apply]

example (R : Type*) [CommRing R] :
    MatrixAlgebras.basis 2 R 2 * MatrixAlgebras.basis 2 R 0 = MatrixAlgebras.basis 2 R 2 := by
  rw [show MatrixAlgebras.basis 2 R 2 = Matrix.single 1 0 1 from
      MatrixAlgebras.basis_apply 2 R 1 0,
    show MatrixAlgebras.basis 2 R 0 = Matrix.single 0 0 1 from
      MatrixAlgebras.basis_apply 2 R 0 0]
  ext p r
  fin_cases p <;> fin_cases r <;> simp [Matrix.mul_apply, Matrix.single_apply]

example (R : Type*) [CommRing R] :
    MatrixAlgebras.basis 2 R 2 * MatrixAlgebras.basis 2 R 1 = MatrixAlgebras.basis 2 R 3 := by
  rw [show MatrixAlgebras.basis 2 R 2 = Matrix.single 1 0 1 from
      MatrixAlgebras.basis_apply 2 R 1 0,
    show MatrixAlgebras.basis 2 R 1 = Matrix.single 0 1 1 from
      MatrixAlgebras.basis_apply 2 R 0 1,
    show MatrixAlgebras.basis 2 R 3 = Matrix.single 1 1 1 from
      MatrixAlgebras.basis_apply 2 R 1 1]
  ext p r
  fin_cases p <;> fin_cases r <;> simp [Matrix.mul_apply, Matrix.single_apply]

example (R : Type*) [CommRing R] :
    MatrixAlgebras.basis 2 R 2 * MatrixAlgebras.basis 2 R 2 = 0 := by
  rw [show MatrixAlgebras.basis 2 R 2 = Matrix.single 1 0 1 from
      MatrixAlgebras.basis_apply 2 R 1 0]
  ext p r
  fin_cases p <;> fin_cases r <;> simp [Matrix.mul_apply, Matrix.single_apply]

example (R : Type*) [CommRing R] :
    MatrixAlgebras.basis 2 R 2 * MatrixAlgebras.basis 2 R 3 = 0 := by
  rw [show MatrixAlgebras.basis 2 R 2 = Matrix.single 1 0 1 from
      MatrixAlgebras.basis_apply 2 R 1 0,
    show MatrixAlgebras.basis 2 R 3 = Matrix.single 1 1 1 from
      MatrixAlgebras.basis_apply 2 R 1 1]
  ext p r
  fin_cases p <;> fin_cases r <;> simp [Matrix.mul_apply, Matrix.single_apply]

example (R : Type*) [CommRing R] :
    MatrixAlgebras.basis 2 R 3 * MatrixAlgebras.basis 2 R 0 = 0 := by
  rw [show MatrixAlgebras.basis 2 R 3 = Matrix.single 1 1 1 from
      MatrixAlgebras.basis_apply 2 R 1 1,
    show MatrixAlgebras.basis 2 R 0 = Matrix.single 0 0 1 from
      MatrixAlgebras.basis_apply 2 R 0 0]
  ext p r
  fin_cases p <;> fin_cases r <;> simp [Matrix.mul_apply, Matrix.single_apply]

example (R : Type*) [CommRing R] :
    MatrixAlgebras.basis 2 R 3 * MatrixAlgebras.basis 2 R 1 = 0 := by
  rw [show MatrixAlgebras.basis 2 R 3 = Matrix.single 1 1 1 from
      MatrixAlgebras.basis_apply 2 R 1 1,
    show MatrixAlgebras.basis 2 R 1 = Matrix.single 0 1 1 from
      MatrixAlgebras.basis_apply 2 R 0 1]
  ext p r
  fin_cases p <;> fin_cases r <;> simp [Matrix.mul_apply, Matrix.single_apply]

example (R : Type*) [CommRing R] :
    MatrixAlgebras.basis 2 R 3 * MatrixAlgebras.basis 2 R 2 = MatrixAlgebras.basis 2 R 2 := by
  rw [show MatrixAlgebras.basis 2 R 3 = Matrix.single 1 1 1 from
      MatrixAlgebras.basis_apply 2 R 1 1,
    show MatrixAlgebras.basis 2 R 2 = Matrix.single 1 0 1 from
      MatrixAlgebras.basis_apply 2 R 1 0]
  ext p r
  fin_cases p <;> fin_cases r <;> simp [Matrix.mul_apply, Matrix.single_apply]

example (R : Type*) [CommRing R] :
    MatrixAlgebras.basis 2 R 3 * MatrixAlgebras.basis 2 R 3 = MatrixAlgebras.basis 2 R 3 := by
  rw [show MatrixAlgebras.basis 2 R 3 = Matrix.single 1 1 1 from
      MatrixAlgebras.basis_apply 2 R 1 1]
  ext p r
  fin_cases p <;> fin_cases r <;> simp [Matrix.mul_apply, Matrix.single_apply]

/-! The product of a `2 × 3` and a `3 × 2` matrix, in row-major order. -/

example : matrixMultiplication ℤ 2 3 2 ![1, 2, 3, 4, 5, 6] ![7, 8, 9, 10, 11, 12] =
    ![58, 64, 139, 154] := by
  decide

/-! The determinant of a `2 × 2` matrix is `x_11 x_22 - x_12 x_21`, and that of
`((2, 0, 1), (1, 3, 2), (1, 1, 4))` is `18`. -/

example (R : Type*) [CommRing R] : matrixDeterminant 2 R 0 = X 0 * X 3 - X 1 * X 2 := by
  rw [matrixDeterminant, Matrix.det_fin_two]
  rfl

example : eval ![2, 0, 1, 1, 3, 2, 1, 1, 4] (matrixDeterminant 3 ℤ 0) = 18 := by
  simp only [matrixDeterminant, Matrix.det_fin_three, Matrix.of_apply, map_sub, map_add, map_mul,
    eval_X]
  decide

/-! The inverse of a `2 × 2` matrix is `((x_22, -x_12), (-x_21, x_11)) / (x_11 x_22 - x_12 x_21)`. -/

example (F : Type*) [Field F] :
    let x := StraightLine.Division.vars (2 * 2) F
    let D := x 0 * x 3 - x 1 * x 2
    matrixInverse 2 F = ![x 3 / D, -x 1 / D, -x 2 / D, x 0 / D] := by
  intro x D
  funext k
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp only [matrixInverse, vecOfMatrix, Equiv.symm_apply_apply, Matrix.smul_apply,
    Matrix.adjugate_fin_two, Matrix.det_fin_two, Matrix.of_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [x, D, div_eq_inv_mul] <;> rfl

end Catalogue.Tests.MatrixAlgebras
