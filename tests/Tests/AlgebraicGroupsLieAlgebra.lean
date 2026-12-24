import OpenTanuki.AlgebraicGroups.LieAlgebra
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Checks of the Lie algebra of a matrix group on two presentations of the special linear group
of degree two over `ℚ`: by the inverse determinant coordinate and by the determinant of the
entries. The Jacobians, memberships, brackets, adjoint actions, and the first-order kernel are
compared with values computed independently with sympy. -/

namespace OpenTanuki.Tests

open Matrix MvPolynomial TrivSqZeroExt
open OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup
open OpenTanuki.GroupTheory.Coordinates

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The determinant-one subgroup of `GL_2(S)`. -/
private def detOne (S : Type) [CommRing S] : Subgroup (GL (Fin 2) S) :=
  (GeneralLinearGroup.det : GL (Fin 2) S →* Sˣ).ker

private theorem mem_detOne {S : Type} [CommRing S] (g : GL (Fin 2) S) :
    g ∈ detOne S ↔ g.val.det = 1 := by
  rw [detOne, MonoidHom.mem_ker, ← Units.val_eq_one]
  rfl

/-- The special linear group of degree two, cut out by the inverse determinant coordinate. -/
private noncomputable def slInverseDet : MatrixAlgGroup.{0, 0} ℚ 2 :=
  ofSubgroups ![X (Fin.last (2 * 2)) - 1] (fun S _ _ => detOne S) (by
    intro S _ _ g
    rw [mem_detOne, Satisfies, Fin.forall_fin_one, Matrix.cons_val_zero, map_sub, aeval_X,
      map_one, coordinates_last, sub_eq_zero, Units.val_eq_one, inv_eq_one, ← Units.val_eq_one]
    rfl)

private theorem coordinates_castSucc_apply {S : Type} [CommRing S] (g : GL (Fin 2) S)
    (i j : Fin 2) : coordinates g (Fin.castSucc (finProdFinEquiv (i, j))) = g.val i j := by
  rw [coordinates_castSucc, vecOfMatrix, Equiv.symm_apply_apply]

/-- The special linear group of degree two, cut out by the determinant of the entries. -/
private noncomputable def slEntries : MatrixAlgGroup.{0, 0} ℚ 2 :=
  ofSubgroups ![X (Fin.castSucc (finProdFinEquiv (0, 0))) *
        X (Fin.castSucc (finProdFinEquiv (1, 1))) -
      X (Fin.castSucc (finProdFinEquiv (0, 1))) * X (Fin.castSucc (finProdFinEquiv (1, 0))) - 1]
    (fun S _ _ => detOne S) (by
      intro S _ _ g
      rw [mem_detOne, Satisfies, Fin.forall_fin_one, Matrix.cons_val_zero, map_sub, map_sub,
        map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one, coordinates_castSucc_apply,
        coordinates_castSucc_apply, coordinates_castSucc_apply, coordinates_castSucc_apply,
        sub_eq_zero, Matrix.det_fin_two])

private theorem coordinates_one_eq :
    coordinates (1 : GL (Fin 2) ℚ) = ![1, 0, 0, 1, 1] := by
  funext k
  fin_cases k
  · exact coordinates_castSucc_apply 1 0 0
  · exact coordinates_castSucc_apply 1 0 1
  · exact coordinates_castSucc_apply 1 1 0
  · exact coordinates_castSucc_apply 1 1 1
  · change coordinates (1 : GL (Fin 2) ℚ) (Fin.last (2 * 2)) = 1
    rw [coordinates_last, map_one, inv_one, Units.val_one]

/-- The Jacobian of `δ - 1` at the identity is `(0, 0, 0, 0, 1)`. -/
private theorem jacobian_slInverseDet :
    slInverseDet.jacobian = Matrix.of fun _ => ![0, 0, 0, 0, 1] := by
  ext i k
  fin_cases i
  simp only [jacobian, slInverseDet, ofSubgroups, coordinates_one_eq]
  fin_cases k <;> simp [Fin.ext_iff] <;> rfl

/-- The Jacobian of `x₀x₃ - x₁x₂ - 1` at the identity is `(1, 0, 0, 1, 0)`. -/
private theorem jacobian_slEntries :
    slEntries.jacobian = Matrix.of fun _ => ![1, 0, 0, 1, 0] := by
  ext i k
  fin_cases i
  simp only [jacobian, slEntries, ofSubgroups, coordinates_one_eq]
  fin_cases k <;> simp [Fin.ext_iff, finProdFinEquiv] <;> rfl

private theorem tangentCoordinates_eq (M : Matrix (Fin 2) (Fin 2) ℚ) :
    tangentCoordinates M = ![M 0 0, M 0 1, M 1 0, M 1 1, -(M 0 0 + M 1 1)] := by
  have h : ∀ i j : Fin 2, tangentCoordinates M (Fin.castSucc (finProdFinEquiv (i, j))) = M i j :=
    fun i j => by rw [tangentCoordinates_castSucc, vecOfMatrix, Equiv.symm_apply_apply]
  funext k
  fin_cases k
  · exact h 0 0
  · exact h 0 1
  · exact h 1 0
  · exact h 1 1
  · change tangentCoordinates M (Fin.last (2 * 2)) = -(M 0 0 + M 1 1)
    rw [tangentCoordinates_last, Matrix.trace_fin_two]

private def matX : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 3, -1]
private def matY : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
private def matZ : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 0]

private theorem matX_mem_inverseDet : matX ∈ slInverseDet.lieAlgebra ℚ := by
  rw [mem_lieAlgebra_iff_jacobian, jacobian_slInverseDet, tangentCoordinates_eq]
  refine funext fun i => ?_
  simp [matX, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

private theorem matY_mem_inverseDet : matY ∈ slInverseDet.lieAlgebra ℚ := by
  rw [mem_lieAlgebra_iff_jacobian, jacobian_slInverseDet, tangentCoordinates_eq]
  refine funext fun i => ?_
  simp [matY, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

example : matZ ∉ slInverseDet.lieAlgebra ℚ := by
  rw [mem_lieAlgebra_iff_jacobian, jacobian_slInverseDet, tangentCoordinates_eq]
  intro h
  have := congrFun h ⟨0, Nat.one_pos⟩
  simp [matZ, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at this

example : matX ∈ slEntries.lieAlgebra ℚ := by
  rw [mem_lieAlgebra_iff_jacobian, jacobian_slEntries, tangentCoordinates_eq]
  refine funext fun i => ?_
  simp [matX, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

example : matY ∈ slEntries.lieAlgebra ℚ := by
  rw [mem_lieAlgebra_iff_jacobian, jacobian_slEntries, tangentCoordinates_eq]
  refine funext fun i => ?_
  simp [matY, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

example : matZ ∉ slEntries.lieAlgebra ℚ := by
  rw [mem_lieAlgebra_iff_jacobian, jacobian_slEntries, tangentCoordinates_eq]
  intro h
  have := congrFun h ⟨0, Nat.one_pos⟩
  simp [matZ, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at this

/-- `[X, Y] = !![-3, 2; 0, 3]`. -/
example : ((⁅(⟨matX, matX_mem_inverseDet⟩ : slInverseDet.lieAlgebra ℚ),
    ⟨matY, matY_mem_inverseDet⟩⁆ : slInverseDet.lieAlgebra ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![-3, 2; 0, 3] := by
  rw [lieAlgebra_lie_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [matX, matY]

/-- The matrix `!![2, 1; 1, 1]` with inverse `!![1, -1; -1, 2]`. -/
private def unitG : GL (Fin 2) ℚ where
  val := !![2, 1; 1, 1]
  inv := !![1, -1; -1, 2]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private theorem unitG_mem : unitG ∈ slInverseDet.points ℚ := by
  rw [slInverseDet, points_ofSubgroups, mem_detOne]
  change Matrix.det !![(2 : ℚ), 1; 1, 1] = 1
  rw [Matrix.det_fin_two_of]
  norm_num

/-- `Ad_g X = !![2, 1; 3, -2]`. -/
example : ((slInverseDet.adjoint ⟨unitG, unitG_mem⟩ ⟨matX, matX_mem_inverseDet⟩ :
    slInverseDet.lieAlgebra ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = !![2, 1; 3, -2] := by
  rw [adjoint_apply_coe]
  change !![(2 : ℚ), 1; 1, 1] * matX * !![1, -1; -1, 2] = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matX, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- `Ad_g [X, Y] = !![-13, 20; -8, 13]`. -/
example : ((slInverseDet.adjoint ⟨unitG, unitG_mem⟩
    ⁅(⟨matX, matX_mem_inverseDet⟩ : slInverseDet.lieAlgebra ℚ), ⟨matY, matY_mem_inverseDet⟩⁆ :
    slInverseDet.lieAlgebra ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = !![-13, 20; -8, 13] := by
  rw [adjoint_apply_coe, lieAlgebra_lie_coe]
  change !![(2 : ℚ), 1; 1, 1] * (matX * matY - matY * matX) * !![1, -1; -1, 2] = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matX, matY, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- The matrix `1 + ε !![1, 2; 3, -1]` over `ℚ[ε]`, written by its dual-number entries. -/
private def unitH : GL (Fin 2) (DualNumber ℚ) where
  val := !![inl 1 + inr 1, inr 2; inr 3, inl 1 + inr (-1)]
  inv := !![inl 1 + inr (-1), inr (-2); inr (-3), inl 1 + inr 1]
  val_inv := by
    ext i j : 2 <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j : 2 <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem unitH_mem : unitH ∈ slInverseDet.points (DualNumber ℚ) := by
  rw [slInverseDet, points_ofSubgroups, mem_detOne]
  change Matrix.det !![(inl 1 + inr 1 : DualNumber ℚ), inr 2; inr 3, inl 1 + inr (-1)] = 1
  rw [Matrix.det_fin_two_of]
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp

private theorem unitH_mem_kernel :
    (⟨unitH, unitH_mem⟩ : slInverseDet.points (DualNumber ℚ)) ∈
      slInverseDet.firstOrderKernel ℚ := by
  rw [mem_firstOrderKernel]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitH]

/-- The first-order kernel element `1 + ε !![1, 2; 3, -1]` corresponds to `!![1, 2; 3, -1]`. -/
example : ((Multiplicative.toAdd (slInverseDet.firstOrderKernelEquiv ℚ
    ⟨⟨unitH, unitH_mem⟩, unitH_mem_kernel⟩) : slInverseDet.lieAlgebra ℚ) :
      Matrix (Fin 2) (Fin 2) ℚ) = !![1, 2; 3, -1] := by
  change unitH.val.map snd = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitH]

end OpenTanuki.Tests
