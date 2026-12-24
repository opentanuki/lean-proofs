import Catalogue.SpecialOrthogonalGroups
import Catalogue.ConformalOrthogonalGroups
import Catalogue.AffineGroups
import Catalogue.Support.LieGroups

/-! Checks of the rational maps of the Lie group records: the Cayley transform M002814, the inverse
of the conformal orthogonal group M002838, and the numerator of the conjugation of the affine group
M002841, with values computed by hand from the records' formulas. -/

namespace Catalogue.Tests.RationalLieGroupMaps

open Catalogue Catalogue.LieGroups OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial Matrix
  GroupTheory.Coordinates

/-- The Cayley transform of the quarter turn `X = [[0, -1], [1, 0]]` is `(I - X)(I + X)⁻¹ = -X`. -/
example : MatrixAlgGroup.cayley !![(0 : ℚ), -1; 1, 0] = !![0, 1; -1, 0] := by
  rw [MatrixAlgGroup.cayley, Matrix.inv_eq_left_inv (B := !![1 / 2, 1 / 2; -1 / 2, 1 / 2])]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- The Cayley rational map is regular at `X = [[0, -1], [1, 0]]` and evaluates there to its Cayley
transform. -/
example (i : Fin (2 * 2)) :
    ∃ w : StraightLine.Division.RegularAt (vecOfMatrix !![(0 : ℚ), -1; 1, 0]),
      StraightLine.Division.regularAtToRatFun _ w = cayleyTransform 2 ℚ i ∧
        StraightLine.Division.regularAtEval _ w =
          vecOfMatrix (MatrixAlgGroup.cayley !![(0 : ℚ), -1; 1, 0]) i :=
  MatrixAlgGroup.cayleyRat_spec _ (by norm_num [Matrix.det_fin_two]) i

/-- The entry `(1, 2)` of the inverse of a point of `CO_2` is `A_21 / (A_11² + A_21²)`. -/
example : conformalOrthogonalGroupInverse 2 ℚ 1 =
    algebraMap (MvPolynomial (Fin (2 * 2)) ℚ) (StraightLine.Division.RatFun (2 * 2) ℚ) (X 2) /
      algebraMap (MvPolynomial (Fin (2 * 2)) ℚ) (StraightLine.Division.RatFun (2 * 2) ℚ)
        (X 0 ^ 2 + X 2 ^ 2) := by
  simp [conformalOrthogonalGroupInverse, vecOfMatrix, Fin.sum_univ_two, matrixVariables,
    finProdFinEquiv]

/-- The numerator of the conjugate of `(A', b') = ([[1, 2], [3, 7]], (3, -1))` by
`(A, b) = ([[2, 1], [1, 1]], (1, 2))`, over `det A = 1`, is `([[-6, 17], [-5, 14]], (-22, -19))`. -/
example : (fun j => eval ![2, 1, 1, 1, 1, 2, 1, 2, 3, 7, 3, -1]
    (affineGroupConjugation.numerator 2 ℤ j)) = ![-6, 17, -5, 14, -22, -19] := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [affineGroupConjugation.numerator, LieGroups.affineLinear, Fin.append_left,
      eval_vecOfMatrix, map_mul, RingHom.map_adjugate, eval_matrixVariables]
    simp only [Matrix.adjugate_fin_two]
    revert i; decide
  · simp only [affineGroupConjugation.numerator, LieGroups.affineLinear, LieGroups.affineTranslation,
      Fin.append_right, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, map_sub, map_add, map_mul, map_sum, eval_X, RingHom.map_det, eval_matrixVariables,
      eval_matrixVariables_apply, eval_adjugate_apply, Matrix.mul_apply]
    simp only [Matrix.adjugate_fin_two, Matrix.det_fin_two, Fin.sum_univ_two]
    revert i; decide

end Catalogue.Tests.RationalLieGroupMaps
