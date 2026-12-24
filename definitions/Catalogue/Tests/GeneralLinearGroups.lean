import Catalogue.GeneralLinearGroups
import Catalogue.Support.LieGroups

/-! Checks of O000850 (General linear groups) and its maps M002800 to M002804 for `n = 2` over the
integers, with values computed independently from the records' formulas. The sample points are
`A = [[2, 1], [1, 1]]`, with the inverse determinant coordinate set to `δ = 3` where the formula
allows any value, and `B = [[1, 2], [3, 7]]` with `δ' = 5`. -/

namespace Catalogue.Tests.GeneralLinearGroups

open Catalogue Catalogue.LieGroups OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial Matrix
  GroupTheory.Coordinates

/-- Every invertible matrix is a point of `GL_2` over the integers, `[[2, 1], [1, 1]]` among them. -/
example : (⟨!![2, 1; 1, 1], !![1, -1; -1, 2], by decide, by decide⟩ : GL (Fin 2) ℤ) ∈
    (GeneralLinearGroups.{0, 0} 2 ℤ).points ℤ := by
  rw [MatrixAlgGroup.points_generalLinear]; trivial

/-- The matrix entries of the product are those of `AB = [[5, 11], [4, 9]]`. -/
example : (fun j : Fin 4 =>
    eval ![2, 1, 1, 1, 3, 1, 2, 3, 7, 5] (generalLinearGroupMultiplication 2 ℤ j.castSucc)) =
      ![5, 11, 4, 9] := by
  funext j
  simp only [generalLinearGroupMultiplication, MatrixAlgGroup.mulPoly, Fin.lastCases_castSucc,
    eval_vecOfMatrix, map_mul, eval_matrixVariables]
  revert j; decide

/-- The inverse determinant coordinate of the product is `δδ' = 15`. -/
example : eval ![2, 1, 1, 1, 3, 1, 2, 3, 7, 5] (generalLinearGroupMultiplication 2 ℤ (Fin.last 4)) =
    15 := by
  simp only [generalLinearGroupMultiplication, MatrixAlgGroup.mulPoly, Fin.lastCases_last, map_mul,
    eval_X]
  decide

/-- The matrix entries of the inverse are those of `δ adj(A) = 3 [[1, -1], [-1, 2]]`. -/
example : (fun j : Fin 4 => eval ![2, 1, 1, 1, 3] (generalLinearGroupInverse 2 ℤ j.castSucc)) =
    ![3, -3, -3, 6] := by
  funext j
  simp only [generalLinearGroupInverse, MatrixAlgGroup.invPoly, Fin.lastCases_castSucc,
    eval_vecOfMatrix, eval_mapMatrix_smul, RingHom.map_adjugate, eval_matrixVariables, eval_X]
  simp only [Matrix.adjugate_fin_two]
  revert j; decide

/-- The inverse determinant coordinate of the inverse is `det A = 1`. -/
example : eval ![2, 1, 1, 1, 3] (generalLinearGroupInverse 2 ℤ (Fin.last 4)) = 1 := by
  simp only [generalLinearGroupInverse, MatrixAlgGroup.invPoly, Fin.lastCases_last, RingHom.map_det,
    eval_matrixVariables]
  simp only [Matrix.det_fin_two]
  decide

/-- The coordinates of the point `A = [[2, 1], [1, 1]]` of `GL_2(ℤ)`, whose determinant is `1`. -/
private def gA : GL (Fin 2) ℤ := ⟨!![2, 1; 1, 1], !![1, -1; -1, 2], by decide, by decide⟩

/-- The point `B = [[1, 2], [3, 7]]` of `GL_2(ℤ)`, whose determinant is `1`. -/
private def gB : GL (Fin 2) ℤ := ⟨!![1, 2; 3, 7], !![7, -2; -3, 1], by decide, by decide⟩

private theorem coordinates_gA : MatrixAlgGroup.coordinates gA = ![2, 1, 1, 1, 1] := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [MatrixAlgGroup.coordinates_last]
    rw [show gA.det = 1 from Units.ext (by simp [gA, Matrix.det_fin_two])]
    rfl
  · rw [MatrixAlgGroup.coordinates_castSucc]
    revert j; decide

private theorem coordinates_gB : MatrixAlgGroup.coordinates gB = ![1, 2, 3, 7, 1] := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [MatrixAlgGroup.coordinates_last]
    rw [show gB.det = 1 from Units.ext (by simp [gB, Matrix.det_fin_two])]
    rfl
  · rw [MatrixAlgGroup.coordinates_castSucc]
    revert j; decide

/-- Conjugating `B` by `A` gives `ABA⁻¹ = [[-6, 17], [-5, 14]]`, with inverse determinant `1`. -/
example : (fun i => eval ![2, 1, 1, 1, 1, 1, 2, 3, 7, 1] (generalLinearGroupConjugation 2 ℤ i)) =
    ![-6, 17, -5, 14, 1] := by
  have e : (![2, 1, 1, 1, 1, 1, 2, 3, 7, 1] : Fin 10 → ℤ) =
      Fin.append ![2, 1, 1, 1, 1] ![1, 2, 3, 7, 1] := by decide
  funext i
  have h := MatrixAlgGroup.aeval_conjPoly (R := ℤ) gA gB i
  rw [coordinates_gA, coordinates_gB] at h
  simp only [aeval_eq_eval] at h
  rw [generalLinearGroupConjugation, e, h]
  clear h
  induction i using Fin.lastCases with
  | last =>
    rw [MatrixAlgGroup.coordinates_last,
      show (gA * gB * gA⁻¹).det = 1 from Units.ext (by simp [gA, gB, Matrix.det_fin_two])]
    rfl
  | cast j =>
    rw [MatrixAlgGroup.coordinates_castSucc]
    revert j; decide

/-- The adjoint action of `A` on `X = [[1, 2], [3, 7]]` gives `AXA⁻¹ = [[-6, 17], [-5, 14]]`. -/
example : (fun i => eval ![2, 1, 1, 1, 1, 1, 2, 3, 7] (generalLinearGroupAdjointAction 2 ℤ i)) =
    ![-6, 17, -5, 14] := by
  have e : (![2, 1, 1, 1, 1, 1, 2, 3, 7] : Fin 9 → ℤ) =
      Fin.append ![2, 1, 1, 1, 1] (vecOfMatrix !![(1 : ℤ), 2; 3, 7]) := by decide
  funext i
  have h := MatrixAlgGroup.aeval_adjointPoly (R := ℤ) gA !![1, 2; 3, 7] i
  rw [coordinates_gA] at h
  simp only [aeval_eq_eval] at h
  rw [generalLinearGroupAdjointAction, e, h]
  clear h
  revert i; decide

/-- The adjoint representation of `(A, δ)` with `δ = 3` has the entries `3 A_ia adj(A)_bj`. -/
example : (fun i => eval ![2, 1, 1, 1, 3] (generalLinearGroupAdjointRepresentation 2 ℤ i)) =
    ![6, -6, 3, -3, -6, 12, -3, 6, 3, -3, 3, -3, -3, 6, -3, 6] := by
  funext i
  simp only [generalLinearGroupAdjointRepresentation, eval_vecOfMatrix]
  simp only [vecOfMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_mul, eval_X,
    eval_matrixVariables_apply, eval_adjugate_apply]
  simp only [Matrix.adjugate_fin_two, Matrix.map_apply, eval_matrixVariables_apply]
  revert i; decide

end Catalogue.Tests.GeneralLinearGroups
