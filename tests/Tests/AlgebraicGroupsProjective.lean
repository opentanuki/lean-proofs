import OpenTanuki.AlgebraicGroups.ProjectiveLinear
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Checks of the projective linear group `PGL_n` as the automorphism group of the matrix algebra
`M_n`, against values computed independently with sympy: matrices of degree `4` acting on `2 × 2`
matrices flattened row by row. -/

namespace OpenTanuki.Tests

open Matrix OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup

/-- The invertible matrix `A` with inverse `B`. -/
private def unitOf {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℚ) (h1 : A * B = 1) (h2 : B * A = 1) :
    GL (Fin m) ℚ := ⟨A, B, h1, h2⟩

/-- The matrix of conjugation by `[[1, 1], [0, 1]]`, the Kronecker product `g ⊗ (g⁻¹)ᵀ`. -/
private def conjMatrix : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 0, 1, 0; -1, 1, -1, 1; 0, 0, 1, 0; 0, 0, -1, 1]

private def conjMatrixInv : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 0, -1, 0; 1, 1, -1, -1; 0, 0, 1, 0; 0, 0, 1, 1]

/-- The matrix of the transpose `X ↦ Xᵀ`, an anti-automorphism of `M_2`. -/
private def transposeMatrix : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]

/-- The matrix of conjugation by `[[1, 1], [0, 1]]` lies in `PGL_2`. -/
example : unitOf conjMatrix conjMatrixInv (by decide +kernel) (by decide +kernel) ∈
    (projectiveLinear.{0, 0} ℚ 2).points ℚ := by
  rw [mem_points_projectiveLinear, preservesProducts_iff]
  decide +kernel

/-- The matrix of the transpose does not lie in `PGL_2`: the transpose reverses products. -/
example : unitOf transposeMatrix transposeMatrix (by decide +kernel) (by decide +kernel) ∉
    (projectiveLinear.{0, 0} ℚ 2).points ℚ := by
  rw [mem_points_projectiveLinear, preservesProducts_iff]
  decide +kernel

/-- The image of `[[1, 1], [0, 1]]` in `PGL_2` is the matrix of conjugation computed with sympy. -/
example : (toProjectiveLinear.{0, 0} ℚ 2 ℚ
    (unitOf !![1, 1; 0, 1] !![1, -1; 0, 1] (by decide +kernel) (by decide +kernel))).val.val =
      conjMatrix := by
  ext p q
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [toProjectiveLinear_apply]
  revert i j a b
  decide +kernel

/-- The scalar matrix `2` maps to the identity of `PGL_2`. -/
example : toProjectiveLinear.{0, 0} ℚ 2 ℚ
    (GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (2 : ℚ) two_ne_zero)) = 1 := by
  rw [← MonoidHom.mem_ker, ker_toProjectiveLinear_eq_range_scalar]
  exact ⟨_, rfl⟩

end OpenTanuki.Tests
