import OpenTanuki.AlgebraicGroups.ExponentialPoints

/-! Tests of the exponential landing in the group, against values computed independently with
sympy: the exponential of the strictly upper triangular matrix `[[0, 1, 2], [0, 0, 3], [0, 0, 0]]`
is the point `[[1, 1, 7/2], [0, 1, 3], [0, 0, 1]]` of the unipotent group over `ℚ`, and the
exponential of `[[0, 1], [0, 0]]`, which is skew-adjoint for the symplectic form
`[[0, 1], [-1, 0]]`, is the point `[[1, 1], [0, 1]]` of its isometry group. -/

namespace Tests.AlgebraicGroupsExponentialPoints

open OpenTanuki OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup Matrix

/-- A strictly upper triangular matrix. -/
def X : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 2; 0, 0, 3; 0, 0, 0]

theorem X_mem : X ∈ (unipotent.{0, 0} ℚ 3).lieAlgebra ℚ := by
  rw [mem_lieAlgebra_unipotent]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [X]
  · fin_cases i <;> simp [X]

theorem expTrunc_X : expTrunc ℚ 3 X = !![1, 1, 7/2; 0, 1, 3; 0, 0, 1] := by
  simp only [expTrunc, Finset.sum_range_succ, Finset.sum_range_zero, Ring.inverse_eq_inv',
    pow_zero, pow_one, pow_two, zero_add]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [X, Matrix.mul_apply, Fin.sum_univ_three, Nat.factorial]

theorem unipotent_point_X :
    ∃ g ∈ (unipotent.{0, 0} ℚ 3).points ℚ, g.val = !![1, 1, 7/2; 0, 1, 3; 0, 0, 1] := by
  obtain ⟨g, hg, hv⟩ := exists_mem_points_unipotent_expTrunc ℚ X_mem (N := 3) (by norm_num)
  exact ⟨g, hg, hv.trans expTrunc_X⟩

/-- The symplectic form `[[0, 1], [-1, 0]]`. -/
def J : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; -1, 0]

/-- A nilpotent matrix skew-adjoint for `J`. -/
def Y : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]

theorem Y_mem : Y ∈ (formIsometry.{0, 0} J).lieAlgebra ℚ := by
  rw [lieAlgebra_formIsometry, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule]
  change Yᵀ * J.map (algebraMap ℚ ℚ) = J.map (algebraMap ℚ ℚ) * -Y
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Y, J, Matrix.mul_apply, Fin.sum_univ_two]

theorem Y_sq : Y ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Y, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

theorem expTrunc_Y : expTrunc ℚ 3 Y = !![1, 1; 0, 1] := by
  simp only [expTrunc, Finset.sum_range_succ, Finset.sum_range_zero, Ring.inverse_eq_inv',
    pow_zero, pow_one, Y_sq, zero_add, smul_zero, add_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Y]

theorem formIsometry_point_Y :
    ∃ g ∈ (formIsometry.{0, 0} J).points ℚ, g.val = !![1, 1; 0, 1] := by
  obtain ⟨g, hg, hv⟩ := exists_mem_points_formIsometry_expTrunc ℚ J Y_mem Y_sq
    (N := 3) (by norm_num) (by norm_num)
  exact ⟨g, hg, hv.trans expTrunc_Y⟩

end Tests.AlgebraicGroupsExponentialPoints
