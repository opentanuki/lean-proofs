import Catalogue.SpecialLinearGroups
import Catalogue.ProjectiveLinearGroups
import Catalogue.OrthogonalGroups
import Catalogue.SpecialOrthogonalGroups
import Catalogue.RotationGroup
import Catalogue.IndefiniteOrthogonalGroups
import Catalogue.IndefiniteSpecialOrthogonalGroups
import Catalogue.LorentzGroup
import Catalogue.SymplecticGroups
import Catalogue.ConformalOrthogonalGroups
import Catalogue.Support.LieGroups

/-! Checks of the classical group records O000851 to O000858, O000863, and O000867 and their maps,
with values computed independently from the records' formulas: `A = [[2, 1], [1, 1]]` and
`B = [[1, 2], [3, 7]]` in `SL_2(ℤ)`, the quarter turns `R_z` and `R_x` about the third and first
axes in `SO(3)`, and the integer Lorentz transformation
`Λ = [[3, 2, 2, 0], [2, 1, 2, 0], [2, 2, 1, 0], [0, 0, 0, 1]]`, which satisfies `Λᵀ η Λ = η` for
`η = diag(-1, 1, 1, 1)`. -/

namespace Catalogue.Tests.ClassicalGroups

open Catalogue Catalogue.LieGroups OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial Matrix
  GroupTheory.Coordinates

/-! ### Special linear groups -/

/-- The matrix `A` of determinant `1` is a point of `SL_2(ℤ)`. -/
example : (⟨!![2, 1; 1, 1], !![1, -1; -1, 2], by decide, by decide⟩ : GL (Fin 2) ℤ) ∈
    (SpecialLinearGroups.{0, 0} 2 ℤ).points ℤ := by
  rw [MatrixAlgGroup.mem_points_specialLinear]; decide

/-- The matrix `[[1, 1], [1, 0]]` of determinant `-1` is not a point of `SL_2(ℤ)`. -/
example : (⟨!![1, 1; 1, 0], !![0, 1; 1, -1], by decide, by decide⟩ : GL (Fin 2) ℤ) ∉
    (SpecialLinearGroups.{0, 0} 2 ℤ).points ℤ := by
  rw [MatrixAlgGroup.mem_points_specialLinear]; decide

example : (fun j => eval ![2, 1, 1, 1, 1, 2, 3, 7] (specialLinearGroupMultiplication 2 ℤ j)) =
    ![5, 11, 4, 9] := by
  funext j
  simp only [specialLinearGroupMultiplication, glMulPoly, eval_vecOfMatrix, map_mul,
    eval_matrixVariables]
  revert j; decide

example : (fun j => eval ![2, 1, 1, 1] (specialLinearGroupInverse 2 ℤ j)) = ![1, -1, -1, 2] := by
  funext j
  simp only [specialLinearGroupInverse, slInvPoly, eval_vecOfMatrix, RingHom.map_adjugate,
    eval_matrixVariables]
  simp only [Matrix.adjugate_fin_two]
  revert j; decide

example : (fun j => eval ![2, 1, 1, 1, 1, 2, 3, 7] (specialLinearGroupConjugation 2 ℤ j)) =
    ![-6, 17, -5, 14] := by
  funext j
  simp only [specialLinearGroupConjugation, slConjPoly, eval_vecOfMatrix, map_mul,
    RingHom.map_adjugate, eval_matrixVariables]
  simp only [Matrix.adjugate_fin_two]
  revert j; decide

/-! ### Projective linear groups -/

/-- The inverse of the conjugation by `A`, whose matrix has the entries `A_ia (A⁻¹)_bj`, is the
conjugation by `A⁻¹`, with the entries `(A⁻¹)_ia A_bj`. -/
example : projectiveLinearGroupInverse 2 ℤ ![2, -2, 1, -1, -2, 4, -1, 2, 1, -1, 1, -1, -1, 2, -1, 2] =
    ![2, 1, -2, -1, 1, 1, -1, -1, -2, -1, 4, 2, -1, -1, 2, 2] := by
  decide

/-- The product of the matrices of the conjugations by `A` and by `A⁻¹` is the identity. -/
example : (fun j => eval (Fin.append ![2, -2, 1, -1, -2, 4, -1, 2, 1, -1, 1, -1, -1, 2, -1, 2]
      ![2, 1, -2, -1, 1, 1, -1, -1, -2, -1, 4, 2, -1, -1, 2, 2])
      (projectiveLinearGroupMultiplication 2 ℤ j)) =
    ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1] := by
  funext j
  simp only [projectiveLinearGroupMultiplication, glMulPoly, eval_vecOfMatrix, map_mul,
    eval_matrixVariables]
  revert j; decide

/-! ### Orthogonal and isometry groups -/

private def rz : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
private def rx : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 0, -1; 0, 1, 0]

/-- The quarter turn `R_z` is a point of `O_3(ℤ)`. -/
example : (⟨rz, rzᵀ, by decide, by decide⟩ : GL (Fin 3) ℤ) ∈ (OrthogonalGroups.{0, 0} 3 ℤ).points ℤ := by
  rw [MatrixAlgGroup.mem_points_formIsometry]
  simp only [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  decide

example : (fun j => eval (Fin.append (vecOfMatrix rz) (vecOfMatrix rx))
    (orthogonalGroupMultiplication 3 ℤ j)) = ![0, 0, 1, 1, 0, 0, 0, 1, 0] := by
  funext j
  simp only [orthogonalGroupMultiplication, glMulPoly, eval_vecOfMatrix, map_mul,
    eval_matrixVariables_left, eval_matrixVariables_right]
  revert j; decide

/-- For the identity form the inverse of `R_z` is its transpose. -/
example : isometryGroupInverse 3 ℤ 1 (vecOfMatrix rz) = ![0, 1, 0, -1, 0, 0, 0, 0, 1] := by
  simp only [isometryGroupInverse, LinearMap.coe_mk, AddHom.coe_mk, inv_one, Matrix.one_mul,
    Matrix.mul_one]
  decide

/-- The Lorentz form is its own inverse. -/
private theorem lorentzForm_inv : (MatrixAlgGroup.lorentzForm ℤ)⁻¹ = MatrixAlgGroup.lorentzForm ℤ :=
  Matrix.inv_eq_left_inv (by decide)

/-- For the Minkowski form the inverse of `Λ` is `η Λᵀ η`. -/
example : isometryGroupInverse 4 ℤ (MatrixAlgGroup.lorentzForm ℤ)
    ![3, 2, 2, 0, 2, 1, 2, 0, 2, 2, 1, 0, 0, 0, 0, 1] =
      ![3, -2, -2, 0, -2, 1, 2, 0, -2, 2, 1, 0, 0, 0, 0, 1] := by
  simp only [isometryGroupInverse, LinearMap.coe_mk, AddHom.coe_mk, lorentzForm_inv]
  decide

/-- For the identity form, conjugating `R_x` by `R_z` gives `R_z R_x R_zᵀ`. -/
example : (fun j => eval (Fin.append (vecOfMatrix rz) (vecOfMatrix rx))
    (isometryGroupConjugation 3 ℤ 1 j)) = ![0, 0, 1, 0, 1, 0, -1, 0, 0] := by
  funext j
  rw [isometryGroupConjugation, eval_formConjPoly_matrix, inv_one, Matrix.one_mul, Matrix.mul_one]
  revert j; decide

example : (fun j => eval (Fin.append (vecOfMatrix rz) (vecOfMatrix rx))
    (specialOrthogonalGroupMultiplication 3 ℤ j)) = ![0, 0, 1, 1, 0, 0, 0, 1, 0] := by
  funext j
  simp only [specialOrthogonalGroupMultiplication, glMulPoly, eval_vecOfMatrix, map_mul,
    eval_matrixVariables_left, eval_matrixVariables_right]
  revert j; decide

/-- The quarter turn `R_z` has determinant `1`, so it is a point of `SO(3)` over the integers. -/
example : (⟨rz, rzᵀ, by decide, by decide⟩ : GL (Fin 3) ℤ) ∈ (RotationGroup.{0, 0} ℤ).points ℤ := by
  rw [MatrixAlgGroup.points_specialFormIsometry, Subgroup.mem_inf,
    MatrixAlgGroup.mem_points_formIsometry, MatrixAlgGroup.mem_points_specialLinear]
  simp only [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  constructor
  · decide
  · simp [rz, Matrix.det_fin_three]

example : (fun j => eval (Fin.append (vecOfMatrix rz) (vecOfMatrix rx))
    (rotationGroupMultiplication ℤ j)) = ![0, 0, 1, 1, 0, 0, 0, 1, 0] := by
  funext j
  simp only [rotationGroupMultiplication, glMulPoly, eval_vecOfMatrix, map_mul,
    eval_matrixVariables_left, eval_matrixVariables_right]
  revert j; decide

/-- The adjoint action of `R_z` on `ω = (1, 2, 3)` gives `R_z ω = (-2, 1, 3)`. -/
example : (fun i => eval (Fin.append (vecOfMatrix rz) ![1, 2, 3]) (rotationGroupAdjointAction ℤ i)) =
    ![-2, 1, 3] := by
  funext i
  simp only [rotationGroupAdjointAction, map_sum, map_mul, eval_X, eval_matrixVariables_apply]
  simp only [Fin.sum_univ_three]
  revert i; decide

/-! ### Indefinite orthogonal and symplectic groups -/

example : (fun j => eval ![2, 1, 1, 1, 1, 2, 3, 7] (indefiniteOrthogonalGroupMultiplication 1 1 ℤ j)) =
    ![5, 11, 4, 9] := by
  funext j
  simp only [indefiniteOrthogonalGroupMultiplication, glMulPoly, eval_vecOfMatrix, map_mul,
    eval_matrixVariables]
  revert j; decide

example : (fun j => eval ![2, 1, 1, 1, 1, 2, 3, 7]
    (indefiniteSpecialOrthogonalGroupMultiplication 1 1 ℤ j)) = ![5, 11, 4, 9] := by
  funext j
  simp only [indefiniteSpecialOrthogonalGroupMultiplication, glMulPoly, eval_vecOfMatrix, map_mul,
    eval_matrixVariables]
  revert j; decide

example : (fun j => eval ![2, 1, 1, 1, 1, 2, 3, 7] (symplecticGroupMultiplication 1 ℤ j)) =
    ![5, 11, 4, 9] := by
  funext j
  simp only [symplecticGroupMultiplication, glMulPoly, eval_vecOfMatrix, map_mul,
    eval_matrixVariables]
  revert j; decide

/-- The matrix `A` of determinant `1` is symplectic for `n = 1`, where `Sp_2 = SL_2`. -/
example : (⟨!![2, 1; 1, 1], !![1, -1; -1, 2], by decide, by decide⟩ : GL (Fin (1 + 1)) ℤ) ∈
    (SymplecticGroups.{0, 0} 1 ℤ).points ℤ := by
  rw [MatrixAlgGroup.mem_points_formIsometry, MatrixAlgGroup.map_symplecticForm]
  decide

/-! ### Lorentz group -/

private def lam : Matrix (Fin 4) (Fin 4) ℤ := !![3, 2, 2, 0; 2, 1, 2, 0; 2, 2, 1, 0; 0, 0, 0, 1]

/-- The integer matrix `Λ` is a point of the Lorentz group over the integers. -/
example : (⟨lam, MatrixAlgGroup.lorentzForm ℤ * lamᵀ * MatrixAlgGroup.lorentzForm ℤ,
    by decide, by decide⟩ : GL (Fin 4) ℤ) ∈ (LorentzGroup.{0, 0} ℤ).points ℤ := by
  rw [MatrixAlgGroup.mem_points_formIsometry, MatrixAlgGroup.map_lorentzForm]
  decide

example : (fun j => eval (Fin.append (vecOfMatrix lam) (vecOfMatrix lam))
    (lorentzGroupMultiplication ℤ j)) = ![17, 12, 12, 0, 12, 9, 8, 0, 12, 8, 9, 0, 0, 0, 0, 1] := by
  funext j
  simp only [lorentzGroupMultiplication, glMulPoly, eval_vecOfMatrix, map_mul,
    eval_matrixVariables_left, eval_matrixVariables_right]
  revert j; decide

/-- The adjoint action of `Λ` on `X = J_1 + 2J_2 + 3J_3 + 4K_1 + 5K_2 + 6K_3` has the coordinates
`(-15, 12, -7, 0, 9, 20)`. -/
example : (fun i => eval (Fin.append (vecOfMatrix lam) ![1, 2, 3, 4, 5, 6])
    (lorentzGroupAdjointAction ℤ i)) = ![-15, 12, -7, 0, 9, 20] := by
  let x : Fin (4 * 4 + 6) → ℤ := Fin.append (vecOfMatrix lam) ![1, 2, 3, 4, 5, 6]
  have hL : (eval x).mapMatrix (matrixVariables ℤ (n := 4) (Fin.castAdd 6)) = lam :=
    eval_matrixVariables_left _ _
  have hS : (eval x).mapMatrix
      (∑ k, (X (Fin.natAdd (4 * 4) k) : MvPolynomial (Fin (4 * 4 + 6)) ℤ) •
        (MatrixAlgGroup.lorentzMatrix k).map (Int.castRingHom (MvPolynomial (Fin (4 * 4 + 6)) ℤ))) =
      ∑ k, (![1, 2, 3, 4, 5, 6] : Fin 6 → ℤ) k • MatrixAlgGroup.lorentzMatrix k := by
    ext i j
    simp only [x, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      map_sum, smul_eq_mul, map_mul, eval_X, Fin.append_right, eq_intCast, map_intCast]
    revert i j; decide
  have hη : (eval x).mapMatrix ((MatrixAlgGroup.lorentzForm ℤ).map C) =
      MatrixAlgGroup.lorentzForm ℤ := by
    ext i j; simp
  have hT : (eval x).mapMatrix (matrixVariables ℤ (n := 4) (Fin.castAdd 6)).transpose = lamᵀ := by
    rw [← hL]; rfl
  have hY : (eval x).mapMatrix (lorentzGroupAdjointAction.conjugate ℤ) =
      lam * (∑ k, (![1, 2, 3, 4, 5, 6] : Fin 6 → ℤ) k • MatrixAlgGroup.lorentzMatrix k) *
        MatrixAlgGroup.lorentzForm ℤ * lamᵀ * MatrixAlgGroup.lorentzForm ℤ := by
    simp only [lorentzGroupAdjointAction.conjugate, map_mul, hL, hS, hη, hT]
  have hk : ∀ k, eval x (lorentzGroupAdjointAction ℤ k) =
      ((eval x).mapMatrix (lorentzGroupAdjointAction.conjugate ℤ))
        (lorentzGroupAdjointAction.position k).1 (lorentzGroupAdjointAction.position k).2 :=
    fun k => rfl
  funext i
  rw [hk, hY]
  revert i; decide

end Catalogue.Tests.ClassicalGroups
