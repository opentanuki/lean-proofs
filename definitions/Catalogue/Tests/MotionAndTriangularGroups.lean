import Catalogue.SpecialEuclideanGroups
import Catalogue.RigidMotionGroup
import Catalogue.SimilarityGroups
import Catalogue.SpecialLinearBorelSubgroups
import Catalogue.UnitriangularGroups
import Catalogue.HeisenbergGroups
import Catalogue.CompactG2
import Catalogue.SplitG2
import Catalogue.Support.LieGroups

/-! Checks of the affine, Euclidean, similarity, triangular, Heisenberg, and `G₂` records O000868 to
O000877 and their maps, with values computed independently from the records' formulas. -/

namespace Catalogue.Tests.MotionAndTriangularGroups

open Catalogue Catalogue.LieGroups OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial Matrix
  GroupTheory.Coordinates

/-! ### Affine groups, with `(A, b) = ([[2, 1], [1, 1]], (1, 2))` and
`(A', b') = ([[1, 2], [3, 7]], (3, -1))` -/

private def p1 : Fin (2 * 2 + 2) → ℤ := ![2, 1, 1, 1, 1, 2]
private def p2 : Fin (2 * 2 + 2) → ℤ := ![1, 2, 3, 7, 3, -1]

example : (fun j => eval (Fin.append p1 p2) (affineGroupMultiplication 2 ℤ (Fin.castAdd 2 j))) =
    ![5, 11, 4, 9] := by
  funext j
  simp only [affineGroupMultiplication, LieGroups.affineLinear, Fin.append_left, eval_vecOfMatrix,
    map_mul, eval_matrixVariables]
  revert j; decide

example : (fun j => eval (Fin.append p1 p2) (affineGroupMultiplication 2 ℤ (Fin.natAdd (2 * 2) j))) =
    ![6, 4] := by
  funext j
  simp only [affineGroupMultiplication, LieGroups.affineLinear, LieGroups.affineTranslation,
    Fin.append_right, Pi.add_apply, Matrix.mulVec, dotProduct, map_add, map_sum, map_mul, eval_X,
    eval_matrixVariables_apply]
  revert j; decide

/-- The numerator of the inverse of `(A, b)`, over `det A = 1`, is `(adj(A), -adj(A) b)`. -/
example : (fun j => eval p1 (affineGroupInverse.numerator 2 ℤ j)) = ![1, -1, -1, 2, 1, -3] := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [affineGroupInverse.numerator, LieGroups.affineLinear, Fin.append_left,
      eval_vecOfMatrix, RingHom.map_adjugate, eval_matrixVariables]
    simp only [Matrix.adjugate_fin_two]
    revert i; decide
  · simp only [affineGroupInverse.numerator, LieGroups.affineLinear, LieGroups.affineTranslation,
      Fin.append_right, Pi.neg_apply, Matrix.mulVec, dotProduct, map_neg, map_sum, map_mul, eval_X,
      eval_adjugate_apply, eval_matrixVariables]
    simp only [Matrix.adjugate_fin_two, Fin.sum_univ_two]
    revert i; decide

/-! ### Euclidean and similarity groups -/

private def q1 : Fin (2 * 2 + 2) → ℤ := ![0, -1, 1, 0, 1, 2]
private def q2 : Fin (2 * 2 + 2) → ℤ := ![0, 1, -1, 0, 3, 4]

/-- The inverse of the quarter turn `R` with translation `t = (1, 2)` is `(Rᵀ, -Rᵀ t)`. -/
example : (fun j => eval q1 (specialEuclideanGroupInverse 2 ℤ j)) = ![0, 1, -1, 0, -2, 1] := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [specialEuclideanGroupInverse, LieGroups.affineLinear, Fin.append_left,
      eval_vecOfMatrix, eval_mapMatrix_transpose, eval_matrixVariables]
    revert i; decide
  · simp only [specialEuclideanGroupInverse, LieGroups.affineLinear, LieGroups.affineTranslation,
      Fin.append_right, Pi.neg_apply, Matrix.mulVec, dotProduct, map_neg, map_sum, map_mul, eval_X,
      Matrix.transpose_apply, eval_matrixVariables_apply]
    simp only [Fin.sum_univ_two]
    revert i; decide

example : (fun j => eval (Fin.append q1 q2)
    (specialEuclideanGroupConjugation 2 ℤ (Fin.castAdd 2 j))) = ![0, 1, -1, 0] := by
  funext j
  simp only [specialEuclideanGroupConjugation, LieGroups.affineLinear, Fin.append_left,
    eval_vecOfMatrix, map_mul, eval_mapMatrix_transpose, eval_matrixVariables]
  revert j; decide

/-- The adjoint action of the quarter turn `R_z` with translation `t = (1, 2, 3)` on the twist
`(ω, v) = ((1, 0, 2), (0, 1, 1))` is `(R_z ω, R_z v + t × R_z ω) = ((0, 1, 2), (0, -2, 2))`. -/
example : (fun i => eval ![0, -1, 0, 1, 0, 0, 0, 0, 1, 1, 2, 3, 1, 0, 2, 0, 1, 1]
    (rigidMotionAdjointAction ℤ (Fin.castAdd 3 i))) = ![0, 1, 2] := by
  funext i
  simp only [rigidMotionAdjointAction, LieGroups.affineLinear, Fin.append_left, Matrix.mulVec,
    dotProduct, map_sum, map_mul, eval_X, eval_matrixVariables_apply]
  simp only [Fin.sum_univ_three]
  revert i; decide

example : eval ![0, -1, 0, 1, 0, 0, 0, 0, 1, 1, 2, 3, 1, 0, 2, 0, 1, 1]
    (rigidMotionAdjointAction ℤ (Fin.natAdd 3 0)) = 0 := by
  simp only [rigidMotionAdjointAction, LieGroups.affineLinear, LieGroups.affineTranslation,
    Fin.append_right, Pi.add_apply, cross_apply, Matrix.cons_val_zero, map_add, map_sub, map_mul,
    eval_X, Matrix.mulVec, dotProduct, map_sum, eval_matrixVariables_apply]
  simp only [Fin.sum_univ_three]
  decide

example : eval ![0, -1, 0, 1, 0, 0, 0, 0, 1, 1, 2, 3, 1, 0, 2, 0, 1, 1]
    (rigidMotionAdjointAction ℤ (Fin.natAdd 3 2)) = 2 := by
  simp only [rigidMotionAdjointAction, LieGroups.affineLinear, LieGroups.affineTranslation,
    Fin.append_right, Pi.add_apply, cross_apply, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, map_add, map_sub, map_mul, eval_X, Matrix.mulVec, dotProduct, map_sum,
    eval_matrixVariables_apply]
  simp only [Fin.sum_univ_three]
  decide
/-- The numerator of the inverse of the similarity `p ↦ Sp + (1, 1)`, `S = [[1, -2], [2, 1]]`. -/
example : (fun j => eval ![1, -2, 2, 1, 1, 1] (similarityGroupInverse.numerator 2 ℤ j)) =
    ![1, 2, -2, 1, -3, 1] := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [similarityGroupInverse.numerator, LieGroups.affineLinear, Fin.append_left,
      eval_vecOfMatrix, eval_mapMatrix_transpose, eval_matrixVariables]
    revert i; decide
  · simp only [similarityGroupInverse.numerator, LieGroups.affineLinear, LieGroups.affineTranslation,
      Fin.append_right, Pi.neg_apply, Matrix.mulVec, dotProduct, map_neg, map_sum, map_mul, eval_X,
      Matrix.transpose_apply, eval_matrixVariables_apply]
    simp only [Fin.sum_univ_two]
    revert i; decide

/-! ### Triangular and Heisenberg groups -/

/-- The product of `U = [[2, 3], [0, 5]]` with `δ = 6` and `V = [[1, 4], [0, 7]]` with `δ' = 10`. -/
example : (fun j => eval ![2, 3, 5, 6, 1, 4, 7, 10] (borelSubgroupMultiplication 2 ℤ j)) =
    ![2, 29, 35, 60] := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [borelSubgroupMultiplication, Fin.lastCases_last, map_mul, eval_X]
    decide
  · simp only [borelSubgroupMultiplication, Fin.lastCases_castSucc, eval_upperEntries, map_mul,
      eval_upperVariables]
    revert i; decide

/-- The inverse of `U = [[2, 3], [0, 5]]` with `δ = 6` is `(6 adj(U), 2 · 5)`. -/
example : (fun j => eval ![2, 3, 5, 6] (borelSubgroupInverse 2 ℤ j)) = ![30, -18, 12, 10] := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [borelSubgroupInverse, Fin.lastCases_last, map_prod, eval_upperVariables_apply]
    decide
  · simp only [borelSubgroupInverse, Fin.lastCases_castSucc, eval_upperEntries, eval_mapMatrix_smul,
      RingHom.map_adjugate, eval_upperVariables, eval_X]
    simp only [Matrix.adjugate_fin_two]
    revert i; decide

example : (fun j => eval ![1, 3, 1, 1, 4, 1] (specialLinearBorelSubgroupMultiplication 2 ℤ j)) =
    ![1, 7, 1] := by
  funext j
  simp only [specialLinearBorelSubgroupMultiplication, eval_upperEntries, map_mul, eval_upperVariables]
  revert j; decide

example : (fun j => eval ![1, 3, 1] (specialLinearBorelSubgroupInverse 2 ℤ j)) = ![1, -3, 1] := by
  funext j
  simp only [specialLinearBorelSubgroupInverse, eval_upperEntries, RingHom.map_adjugate,
    eval_upperVariables]
  simp only [Matrix.adjugate_fin_two]
  revert j; decide

/-- The product `I + (N + M + NM)` for `N = (1, 2, 3)` and `M = (4, 5, 6)` in `UT_3`. -/
example : (fun j => eval ![1, 2, 3, 4, 5, 6] (unitriangularGroupMultiplication 3 ℤ j)) =
    ![5, 13, 9] := by
  funext j
  simp only [unitriangularGroupMultiplication, eval_strictEntries, map_add, map_mul,
    eval_strictOfCoords, eval_X]
  revert j; decide

/-- The inverse of `I + N` for `N = (1, 2, 3)` in `UT_3` is `I + (-1, 1, -3)`. -/
example : (fun j => eval ![1, 2, 3] (unitriangularGroupInverse 3 ℤ j)) = ![-1, 1, -3] := by
  funext j
  simp only [unitriangularGroupInverse, eval_strictEntries, map_sum, map_pow, map_neg,
    eval_strictOfCoords, eval_X]
  revert j; decide

/-- Conjugating `I + M`, `M = (4, 5, 6)`, by `I + N`, `N = (1, 2, 3)`, gives `I + (4, -1, 6)`. -/
example : (fun j => eval ![1, 2, 3, 4, 5, 6] (unitriangularGroupConjugation 3 ℤ j)) =
    ![4, -1, 6] := by
  funext j
  simp only [unitriangularGroupConjugation, eval_strictEntries, map_add, map_mul, map_one, map_sum,
    map_pow, map_neg, eval_strictOfCoords, eval_X]
  revert j; decide

/-- The Heisenberg product `(1, 2, 3)(4, 5, 6) = (5, 7, 14)` in `H_3`. -/
example : eval ![1, 2, 3, 4, 5, 6] (heisenbergGroupMultiplication 1 ℤ (Fin.last _)) = 14 := by
  simp only [heisenbergGroupMultiplication, LieGroups.heisenbergVector, LieGroups.heisenbergParts,
    Fin.lastCases_last, map_add, map_sum, map_mul, eval_X, dotProduct]
  decide

example : (fun j : Fin (1 + 1) => eval ![1, 2, 3, 4, 5, 6] (heisenbergGroupMultiplication 1 ℤ j.castSucc)) =
    ![5, 7] := by
  funext j
  simp only [heisenbergGroupMultiplication, LieGroups.heisenbergVector, Fin.lastCases_castSucc]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left, LieGroups.heisenbergParts, Pi.add_apply, map_add, eval_X]
    revert i; decide
  · simp only [Fin.append_right, LieGroups.heisenbergParts, Pi.add_apply, map_add, eval_X]
    revert i; decide

example : eval ![1, 2, 3] (heisenbergGroupInverse 1 ℤ (Fin.last _)) = -1 := by
  simp only [heisenbergGroupInverse, LieGroups.heisenbergVector, LieGroups.heisenbergParts,
    Fin.lastCases_last, map_add, map_neg, map_sum, map_mul, eval_X, dotProduct]
  decide

example : eval ![1, 2, 3, 4, 5, 6] (heisenbergGroupConjugation 1 ℤ (Fin.last _)) = 3 := by
  simp only [heisenbergGroupConjugation, LieGroups.heisenbergVector, LieGroups.heisenbergParts,
    Fin.lastCases_last, map_add, map_sub, map_sum, map_mul, eval_X, dotProduct]
  decide

/-! ### `G₂` -/

/-- The group law of `G₂` multiplies the diagonal sign changes of the octonion basis. -/
example : (fun j => eval (Fin.append (vecOfMatrix (Matrix.diagonal ![1, -1, 1, -1, 1, -1, 1, -1]))
    (vecOfMatrix (Matrix.diagonal ![1, 1, -1, -1, 1, 1, -1, -1]))) (compactG2Multiplication ℤ j)) =
    vecOfMatrix (Matrix.diagonal ![1, -1, -1, 1, 1, -1, -1, 1]) := by
  funext j
  simp only [compactG2Multiplication, glMulPoly, eval_vecOfMatrix, map_mul,
    eval_matrixVariables_left, eval_matrixVariables_right]
  revert j; decide

end Catalogue.Tests.MotionAndTriangularGroups
