import OpenTanuki.AlgebraicGroups.Coverings

/-! Tests of the unit quaternions as `Spin(3)` against values computed independently in Python
(`code/quaternion_spin3_check.py`): the unit quaternion `q = 1/3 + 2/3 i + 2/3 j` goes
to the point of `Spin(3)` with first column `1/3 + 2/3 e₁e₃ - 2/3 e₂e₃`, and the rotation
covering it is `[[1/9, 8/9, 4/9], [8/9, 1/9, -4/9], [-4/9, 4/9, -7/9]]`, which is the catalogue's
quaternion rotation matrix at `q`; the rotation matrix of `[[3/5, -4/5], [4/5, 3/5]]` is special
orthogonal and `[[3/5, 4/5], [4/5, -3/5]]` is not. -/

namespace Tests.AlgebraicGroupsCoverings

open OpenTanuki OpenTanuki.AlgebraicGroups Catalogue Clifford Quaternion Matrix MvPolynomial

noncomputable instance : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-- The unit quaternion `1/3 + 2/3 i + 2/3 j`. -/
def q : ℍ[ℚ] := ⟨1/3, 2/3, 2/3, 0⟩

theorem q_mem : q ∈ unitary ℍ[ℚ] := by
  rw [Unitary.mem_iff]
  constructor <;> ext <;> norm_num [q]

theorem firstColumn_spin3 (k : Fin (2 ^ 3)) :
    (MatrixAlgGroup.unitQuaternionEquivSpin3 (R := ℚ) ⟨q, q_mem⟩).val.val k ⟨0, by norm_num⟩ =
      ![1/3, 0, 0, 0, 0, 2/3, -2/3, 0] k := by
  change leftMatrix (Spin3.ofQuaternion _ q) k ⟨0, by norm_num⟩ = _
  rw [leftMatrix_apply_zero, Spin3.ofQuaternion_apply]
  fin_cases k <;> norm_num [q]

theorem spinCovering_q :
    (MatrixAlgGroup.spinCovering (fun _ => isUnit_one) ℚ
      (MatrixAlgGroup.unitQuaternionEquivSpin3 (R := ℚ) ⟨q, q_mem⟩)).val.val =
      !![1/9, 8/9, 4/9; 8/9, 1/9, -4/9; -4/9, 4/9, -7/9] := by
  ext r c
  have h := MatrixAlgGroup.spinCovering_unitQuaternionEquivSpin3 (R := ℚ) ⟨q, q_mem⟩
    (finProdFinEquiv (r, c))
  simp only [vecOfMatrix, Equiv.symm_apply_apply] at h
  rw [h]
  fin_cases r <;> fin_cases c <;> norm_num [quaternionRotationMatrix, vecOfMatrix, q]

theorem specialOrthogonal_rotation :
    (!![3/5, -4/5; 4/5, 3/5] : Matrix (Fin 2) (Fin 2) ℚ)ᵀ * !![3/5, -4/5; 4/5, 3/5] = 1 ∧
      (!![3/5, -4/5; 4/5, 3/5] : Matrix (Fin 2) (Fin 2) ℚ).det = 1 :=
  (specialOrthogonal_two_iff _).mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> norm_num, by norm_num⟩

theorem not_specialOrthogonal_reflection :
    ¬ ((!![3/5, 4/5; 4/5, -3/5] : Matrix (Fin 2) (Fin 2) ℚ)ᵀ * !![3/5, 4/5; 4/5, -3/5] = 1 ∧
      (!![3/5, 4/5; 4/5, -3/5] : Matrix (Fin 2) (Fin 2) ℚ).det = 1) := by
  rw [specialOrthogonal_two_iff]
  rintro ⟨h, -⟩
  have := congrFun (congrFun h 1) 1
  norm_num at this

end Tests.AlgebraicGroupsCoverings
