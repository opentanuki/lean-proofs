import OpenTanuki.AlgebraicGroups.ClassicalLie
import OpenTanuki.AlgebraicGroups.Lorentz
import OpenTanuki.AlgebraicGroups.UnitaryLie
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Checks of the classical matrix groups, the Cayley transform, the affine, conformal, and
similarity groups, the Lorentz group, and the identifications of their Lie algebras with the
catalogue's records, against values computed independently with sympy. -/

namespace OpenTanuki.Tests

open Matrix OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup Catalogue
open OpenTanuki.GroupTheory.Coordinates

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem map_algebraMap_self {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) :
    M.map (algebraMap ℚ ℚ) = M :=
  Matrix.ext fun _ _ => rfl

/-- The invertible matrix `A` with inverse `B`. -/
private def unitOf {m : ℕ} {S : Type} [CommRing S] (A B : Matrix (Fin m) (Fin m) S)
    (h1 : A * B = 1) (h2 : B * A = 1) : GL (Fin m) S := ⟨A, B, h1, h2⟩

private def formB : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 2]

/-- `diag(1, -1)` is an isometry of `diag(1, 2)`, and the swap is not. -/
example : unitOf !![1, 0; 0, -1] !![1, 0; 0, -1] (by decide +kernel) (by decide +kernel) ∈
    (formIsometry.{0, 0} formB).points ℚ := by
  rw [mem_points_formIsometry, map_algebraMap_self]
  decide +kernel

example : unitOf !![0, 1; 1, 0] !![0, 1; 1, 0] (by decide +kernel) (by decide +kernel) ∉
    (formIsometry.{0, 0} formB).points ℚ := by
  rw [mem_points_formIsometry, map_algebraMap_self]
  decide +kernel

example : !![0, -2; 1, 0] ∈ (formIsometry.{0, 0} formB).lieAlgebra ℚ := by
  rw [lieAlgebra_formIsometry, map_algebraMap_self, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  decide +kernel

example : !![0, 1; 1, 0] ∉ (formIsometry.{0, 0} formB).lieAlgebra ℚ := by
  rw [lieAlgebra_formIsometry, map_algebraMap_self, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  decide +kernel

/-- `det = 1` cuts out the special linear group. -/
example : unitOf !![2, 1; 1, 1] !![1, -1; -1, 2] (by decide +kernel) (by decide +kernel) ∈
    (specialLinear.{0, 0} ℚ 2).points ℚ := by
  rw [mem_points_specialLinear]
  decide +kernel

example : symplecticForm 1 ℚ = !![0, -1; 1, 0] := by decide +kernel

example : (!![1, 1; 0, 1] : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℚ)ᵀ * symplecticForm 1 ℚ *
    !![1, 1; 0, 1] = symplecticForm 1 ℚ := by decide +kernel

example : indefiniteForm 1 2 ℚ = Matrix.diagonal ![1, -1, -1] := by decide +kernel

/-- The Cayley transform of an alternating `3 × 3` matrix, computed with sympy. -/
private def zSkew : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 2; -1, 0, 3; -2, -3, 0]

private def cZ : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1 / 3, -14 / 15, 2 / 15; -2 / 3, -1 / 3, -2 / 3; 2 / 3, 2 / 15, -11 / 15]

private theorem cayley_zSkew : cayley zSkew = cZ := by
  have hinv : (1 + zSkew)⁻¹ = !![2 / 3, -7 / 15, 1 / 15; -1 / 3, 1 / 3, -1 / 3; 1 / 3, 1 / 15, 2 / 15] :=
    Matrix.inv_eq_right_inv (by decide +kernel)
  rw [cayley, hinv]
  decide +kernel

example : cZᵀ * cZ = 1 := by decide +kernel

example : (cayley zSkew).det = 1 := by
  rw [cayley_zSkew, Matrix.det_fin_three]
  decide +kernel

/-- `[E_12, E_21] = H_1` in `sl_2`, through the identification with the Lie algebra of `SL_2`. -/
example : ((specialLinearLieEquiv 2 ℚ
    ⁅SpecialLinearLieAlgebras.basis 2 ℚ 0, SpecialLinearLieAlgebras.basis 2 ℚ 1⁆ :
      (specialLinear.{0, 0} ℚ 2).lieAlgebra ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; 0, -1] := by
  rw [LieEquiv.map_lie, lieAlgebra_lie_coe, specialLinearLieEquiv_basis,
    specialLinearLieEquiv_basis]
  decide +kernel

/-- `[A_12, A_13] = -A_23` in `so_3`, through the identification with the Lie algebra of `O_3`. -/
example : ((orthogonalLieEquiv 3 ℚ two_ne_zero
    ⁅OrthogonalLieAlgebras.basis 3 ℚ 0, OrthogonalLieAlgebras.basis 3 ℚ 1⁆ :
      (formIsometry.{0, 0} (1 : Matrix (Fin 3) (Fin 3) ℚ)).lieAlgebra ℚ) :
        Matrix (Fin 3) (Fin 3) ℚ) = !![0, 0, 0; 0, 0, -1; 0, 1, 0] := by
  rw [LieEquiv.map_lie, lieAlgebra_lie_coe, orthogonalLieEquiv_basis, orthogonalLieEquiv_basis]
  decide +kernel

example : affineMatrix !![(1 : ℚ), 2; 3, 4] ![5, 6] = !![1, 2, 5; 3, 4, 6; 0, 0, 1] := by
  decide +kernel

example : (affineMatrix !![(1 : ℚ), 2; 3, 4] ![5, 6]).det = -2 := by
  rw [det_affineMatrix, Matrix.det_fin_two_of]
  norm_num

/-- A rotation by a right angle followed by a translation lies in the Lie algebra of `SE(2)`. -/
example : !![0, -1, 1; 1, 0, 2; 0, 0, 0] ∈
    (specialFormIsometry.{0, 0} (1 : Matrix (Fin 2) (Fin 2) ℚ)).affine.lieAlgebra ℚ := by
  rw [mem_lieAlgebra_affine, lieAlgebra_specialFormIsometry, map_algebraMap_self]
  refine ⟨by decide +kernel, ?_⟩
  rw [LieSubalgebra.mem_inf]
  refine ⟨?_, ?_⟩
  · rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
      Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
    decide +kernel
  · change (Matrix.traceLinearMap (Fin 2) ℚ ℚ) _ = 0
    rw [Matrix.traceLinearMap_apply]
    decide +kernel

/-- `[[1, -1], [1, 1]]` lies in `CO(2)` with factor `2`, and `[[1, -2], [2, 1]]` has `Xᵀ + X = 2 I`. -/
example : unitOf !![1, -1; 1, 1] !![1 / 2, 1 / 2; -1 / 2, 1 / 2] (by decide +kernel)
    (by decide +kernel) ∈ (conformalOrthogonal.{0, 0} 2 (R := ℚ)).points ℚ := by
  rw [points_conformalOrthogonal]
  exact ⟨2, by decide +kernel⟩

example : !![1, -2; 2, 1] ∈ (conformalOrthogonal.{0, 0} 2 (R := ℚ)).lieAlgebra ℚ := by
  rw [mem_lieAlgebra_conformalOrthogonal]
  exact ⟨2, by decide +kernel⟩

/-- `diag(1, 2)` is not in `CO(2)`: its Gram matrix is `diag(1, 4)`. -/
example : unitOf !![1, 0; 0, 2] !![1, 0; 0, 1 / 2] (by decide +kernel) (by decide +kernel) ∉
    (conformalOrthogonal.{0, 0} 2 (R := ℚ)).points ℚ := by
  rw [points_conformalOrthogonal]
  rintro ⟨c, hc⟩
  rw [show (unitOf !![1, 0; 0, 2] !![1, 0; 0, 1 / 2] (by decide +kernel) (by decide +kernel) :
      GL (Fin 2) ℚ).valᵀ * (unitOf !![1, 0; 0, 2] !![1, 0; 0, 1 / 2] (by decide +kernel)
        (by decide +kernel) : GL (Fin 2) ℚ).val = !![1, 0; 0, 4] by decide +kernel] at hc
  have h0 := congrFun (congrFun hc 0) 0
  have h1 := congrFun (congrFun hc 1) 1
  simp at h0 h1
  linarith

/-- `CO(1)` is `GL_1`: `[3]` lies in it with factor `9`, and every `1 × 1` matrix lies in its Lie
algebra. -/
example : unitOf !![3] !![1 / 3] (by decide +kernel) (by decide +kernel) ∈
    (conformalOrthogonal.{0, 0} 1 (R := ℚ)).points ℚ := by
  rw [points_conformalOrthogonal]
  exact ⟨9, by decide +kernel⟩

example : !![5] ∈ (conformalOrthogonal.{0, 0} 1 (R := ℚ)).lieAlgebra ℚ := by
  rw [mem_lieAlgebra_conformalOrthogonal]
  exact ⟨10, by decide +kernel⟩

/-- The similarity `x ↦ [[1, -1], [1, 1]] x + (5, 7)` of the plane lies in `Sim(2)`, and
`[[1, -2, 3], [2, 1, 4], [0, 0, 0]]` lies in its Lie algebra. -/
example : unitOf !![1, -1, 5; 1, 1, 7; 0, 0, 1] !![1 / 2, 1 / 2, -6; -1 / 2, 1 / 2, -1; 0, 0, 1]
    (by decide +kernel) (by decide +kernel) ∈ (similarity.{0, 0} 2 (R := ℚ)).points ℚ := by
  rw [similarity, points_affine, points_conformalOrthogonal]
  refine ⟨unitOf !![1, -1; 1, 1] !![1 / 2, 1 / 2; -1 / 2, 1 / 2] (by decide +kernel)
    (by decide +kernel), ⟨2, by decide +kernel⟩, ![5, 7], ?_⟩
  decide +kernel

example : !![1, -2, 3; 2, 1, 4; 0, 0, 0] ∈ (similarity.{0, 0} 2 (R := ℚ)).lieAlgebra ℚ := by
  rw [mem_lieAlgebra_similarity]
  exact ⟨by decide +kernel, 2, by decide +kernel⟩

/-- `[J_1, J_2] = J_3` in `se(3)`, through the identification with the Lie algebra of `SE(3)`. -/
example : ((se3LieEquiv ℚ (mul_right_injective₀ two_ne_zero)
    ⁅Se3LieAlgebra.basis ℚ 0, Se3LieAlgebra.basis ℚ 1⁆ :
      (specialFormIsometry.{0, 0} (1 : Matrix (Fin 3) (Fin 3) ℚ)).affine.lieAlgebra ℚ) :
        Matrix (Fin 4) (Fin 4) ℚ) = !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  rw [LieEquiv.map_lie, lieAlgebra_lie_coe, se3LieEquiv_basis, se3LieEquiv_basis]
  decide +kernel

/-- The boost with `γ = 5/4` is a Lorentz transformation. -/
private def boost : Matrix (Fin 4) (Fin 4) ℚ :=
  !![5 / 4, 3 / 4, 0, 0; 3 / 4, 5 / 4, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

example : boostᵀ * lorentzForm ℚ * boost = lorentzForm ℚ := by decide +kernel

/-- The time reversal is a real Lorentz transformation outside `SO⁺(1, 3)`. -/
example : unitOf (Matrix.diagonal ![-1, 1, 1, 1]) (Matrix.diagonal ![-1, 1, 1, 1])
    (by rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp) ∉
      properOrthochronous := by
  rintro ⟨-, h⟩
  norm_num [unitOf] at h

/-- `[K_1, K_2] = -J_3` in the Lorentz algebra, through the identification with the Lie algebra of
`O(1, 3)`. -/
example : ((lorentzLieEquiv ℚ (mul_right_injective₀ two_ne_zero)
    ⁅LorentzLieAlgebra.basis ℚ 3, LorentzLieAlgebra.basis ℚ 4⁆ :
      (formIsometry.{0, 0} (lorentzForm ℚ)).lieAlgebra ℚ) : Matrix (Fin 4) (Fin 4) ℚ) =
        !![0, 0, 0, 0; 0, 0, 1, 0; 0, -1, 0, 0; 0, 0, 0, 0] := by
  rw [LieEquiv.map_lie, lieAlgebra_lie_coe, lorentzLieEquiv_basis, lorentzLieEquiv_basis]
  decide +kernel

/-- `[u_1, u_2] = u_3` in `su(2)`, through the identification with the Lie algebra of `SU(2)`. -/
example : ((su2LieEquiv ⁅Su2LieAlgebra.basis ℝ 0, Su2LieAlgebra.basis ℝ 1⁆ :
      (specialUnitary.{0} 2).lieAlgebra ℝ) : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℝ) =
        !![0, 0, 1 / 2, 0; 0, 0, 0, -1 / 2; -1 / 2, 0, 0, 0; 0, 1 / 2, 0, 0] := by
  rw [LieEquiv.map_lie, lieAlgebra_lie_coe, su2LieEquiv_basis, su2LieEquiv_basis]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2RealMatrix, su2Matrix, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- `[T_4, T_5] = (1/2) T_3 + (√3/2) T_8` in `su(3)`, for the Gell-Mann constants `f_345 = 1/2` and
`f_458 = √3/2`, checked on six times the real forms, with entries in `ℤ[√3]`. -/
example : su3Matrix 3 * su3Matrix 4 - su3Matrix 4 * su3Matrix 3 =
    (3 : ℤ√3) • (su3Matrix 2 + (Zsqrtd.sqrtd : ℤ√3) • su3Matrix 7) := by
  decide +kernel

/-- `[T_1, T_2] = T_3` in `su(3)`, through the identification with the Lie algebra of `SU(3)`: the
real form of `T_3 = -(i/2) diag(1, -1, 0)`. -/
example : ((su3LieEquiv ⁅Su3LieAlgebra.basis 0, Su3LieAlgebra.basis 1⁆ :
      (specialUnitary.{0} 3).lieAlgebra ℝ) : Matrix (Fin (3 + 3)) (Fin (3 + 3)) ℝ) =
        !![0, 0, 0, 1 / 2, 0, 0; 0, 0, 0, 0, -1 / 2, 0; 0, 0, 0, 0, 0, 0;
          -1 / 2, 0, 0, 0, 0, 0; 0, 1 / 2, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0] := by
  rw [LieEquiv.map_lie, lieAlgebra_lie_coe, su3LieEquiv_basis, su3LieEquiv_basis,
    su3RealMatrix_eq, su3RealMatrix_eq]
  have h3 : Su3LieAlgebra.toReal 3 = 3 := map_ofNat _ 3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su3Scale, su3IntMatrix, h3, Matrix.mul_apply, Fin.sum_univ_six] <;> norm_num

/-- The image of `T_8` has the entry `-1/√3 = -√3/3` at `(3, 6)`, the real form of the entry
`i/√3` of `T_8 = -(i/(2√3)) diag(1, 1, -2)`. -/
example : ((su3LieEquiv (Su3LieAlgebra.basis 7) : (specialUnitary.{0} 3).lieAlgebra ℝ) :
    Matrix (Fin (3 + 3)) (Fin (3 + 3)) ℝ) 2 5 = -(Real.sqrt 3 / 3) := by
  rw [su3LieEquiv_basis, su3RealMatrix_eq]
  have hs : Su3LieAlgebra.toReal Zsqrtd.sqrtd = Real.sqrt 3 := by
    simp [Su3LieAlgebra.toReal, Zsqrtd.lift_apply_apply]
  simp [su3Scale, su3IntMatrix, hs]
  ring

/-- The inverse of the identification of the Lie algebra of `SO(3)` with `so(3)` sends `L_1` to
`[e_1]×`. -/
example : (((lieAlgebraEquiv_specialOrthogonal_three ℚ (mul_right_injective₀ two_ne_zero)).symm
    (So3LieAlgebra.basis ℚ 0) : (specialFormIsometry.{0, 0} (1 : Matrix (Fin 3) (Fin 3) ℚ)).lieAlgebra ℚ) :
      Matrix (Fin 3) (Fin 3) ℚ) = !![0, 0, 0; 0, 0, -1; 0, 1, 0] := by
  rw [lieAlgebraEquiv_specialOrthogonal_three_basis]
  decide +kernel

end OpenTanuki.Tests
