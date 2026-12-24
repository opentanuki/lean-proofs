import Catalogue.SpecialUnitaryGroups
import Catalogue.SpecialUnitaryGroupSu2
import Catalogue.SpecialUnitaryGroupSu3
import Catalogue.CompactSymplecticGroups
import Catalogue.PinGroups
import Catalogue.Support.LieGroups

/-! Checks of the unitary, compact symplectic, spin, and pin group records O000859 to O000866 and
their maps, with values computed independently from the records' formulas: complex matrices in the
coordinates of their real and imaginary parts, quaternions in the coordinates `(a, b, c, d)`, and
elements of `Cl_{2,0}` in the basis of blades `e_∅, e_1, e_2, e_12`. -/

namespace Catalogue.Tests.UnitaryAndSpinGroups

open Catalogue Catalogue.LieGroups OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial Matrix
  GroupTheory.Coordinates

/-! ### Unitary groups, with `A + iB = [[1, 2], [3, 4]] + i[[5, 6], [7, 8]]` and
`C + iD = [[1, 0], [2, 1]] + i[[0, 1], [1, 1]]` -/

private def ab : Fin (2 * 2 + 2 * 2) → ℤ := ![1, 2, 3, 4, 5, 6, 7, 8]
private def cd : Fin (2 * 2 + 2 * 2) → ℤ := ![1, 0, 2, 1, 0, 1, 1, 1]

/-- The real part `AC - BD` of the product. -/
example : (fun j => eval (Fin.append ab cd) (unitaryGroupMultiplication 2 ℤ (Fin.castAdd (2 * 2) j))) =
    ![-1, -9, 3, -11] := by
  funext j
  simp only [unitaryGroupMultiplication, Fin.append_left, eval_vecOfMatrix, map_sub, map_mul,
    eval_matrixVariables]
  revert j; decide

/-- The imaginary part `AD + BC` of the product. -/
example : (fun j => eval (Fin.append ab cd) (unitaryGroupMultiplication 2 ℤ (Fin.natAdd (2 * 2) j))) =
    ![19, 9, 27, 15] := by
  funext j
  simp only [unitaryGroupMultiplication, Fin.append_right, eval_vecOfMatrix, map_add, map_mul,
    eval_matrixVariables]
  revert j; decide

/-- The inverse of `A + iB` is `Aᵀ - iBᵀ`. -/
example : unitaryGroupInverse 2 ℤ ab = ![1, 3, 2, 4, -5, -7, -6, -8] := by
  decide

/-- The real part of `(A + iB)(C + iD)(Aᵀ - iBᵀ)`. -/
example : (fun j => eval (Fin.append ab cd) (unitaryGroupConjugation 2 ℤ (Fin.castAdd (2 * 2) j))) =
    ![130, 166, 206, 274] := by
  funext j
  simp only [unitaryGroupConjugation, Fin.append_left, eval_vecOfMatrix, map_add, map_sub, map_mul,
    eval_mapMatrix_transpose, eval_matrixVariables]
  revert j; decide

/-- The imaginary part of `(A + iB)(C + iD)(Aᵀ - iBᵀ)`. -/
example : (fun j => eval (Fin.append ab cd) (unitaryGroupConjugation 2 ℤ (Fin.natAdd (2 * 2) j))) =
    ![96, 172, 108, 208] := by
  funext j
  simp only [unitaryGroupConjugation, Fin.append_right, eval_vecOfMatrix, map_add, map_sub, map_mul,
    eval_mapMatrix_transpose, eval_matrixVariables]
  revert j; decide

/-- The group law of `SU(n)` is the product of complex matrices. -/
example : (fun j => eval (Fin.append ab cd)
    (specialUnitaryGroupMultiplication 2 ℤ (Fin.castAdd (2 * 2) j))) = ![-1, -9, 3, -11] := by
  funext j
  simp only [specialUnitaryGroupMultiplication, unitaryGroupMultiplication, Fin.append_left,
    eval_vecOfMatrix, map_sub, map_mul, eval_matrixVariables]
  revert j; decide

/-- The coordinates of a point of `U(1)`: `a + bi` has the real form `[[a, -b], [b, a]]`. -/
example : UnitaryGroups.point (n := 1) (![3, 4] : Fin (1 * 1 + 1 * 1) → ℤ) = !![3, -4; 4, 3] := by
  decide

/-! ### `SU(2)` and `Sp(n)` in quaternion coordinates -/

/-- The product of the quaternions `1 + 2i + 3j + 4k` and `5 + 6i + 7j + 8k`. -/
example : (fun i => eval ![1, 2, 3, 4, 5, 6, 7, 8] (su2Multiplication ℤ i)) = ![-60, 12, 30, 24] := by
  funext i
  fin_cases i <;> simp [su2Multiplication]

example : su2Inverse ℤ ![1, 2, 3, 4] = ![1, -2, -3, -4] := by
  funext i
  fin_cases i <;> simp [su2Inverse, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The adjoint action of `q = 1 + 2i + 3j + 4k` on `u_1 + 2u_2 + 3u_3` is `M(q)(1, 2, 3)`. -/
example : (fun i => eval ![1, 2, 3, 4, 1, 2, 3] (su2AdjointAction ℤ i)) = ![30, -60, -90] := by
  funext i
  fin_cases i <;> simp [su2AdjointAction, Fin.sum_univ_three]

/-- The point of `SU(2)` of the quaternion `i` is the real form of `[[i, 0], [0, -i]]`. -/
example : SpecialUnitaryGroupSu2.point (![0, 1, 0, 0] : Fin 4 → ℤ) =
    !![0, 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0] := by
  decide

/-- The product of two quaternionic `1 × 1` matrices, `1 + 2i + 3j + 4k` and `5 + 6i + 7j + 8k`. -/
example : (fun k => eval ![1, 2, 3, 4, 5, 6, 7, 8] (compactSymplecticGroupMultiplication 1 ℤ k)) =
    ![-60, 12, 30, 24] := by
  funext k
  fin_cases k <;>
    simp [compactSymplecticGroupMultiplication, LieGroups.quaternionComponent,
      LieGroups.quaternionIndex, Matrix.mul_apply, finProdFinEquiv, Fin.divNat, Fin.modNat]

/-- The conjugate transpose of the quaternionic `2 × 2` matrix with the coordinates `1, …, 16`. -/
example : compactSymplecticGroupInverse 2 ℤ (fun j => ((j : ℕ) + 1 : ℤ)) =
    ![1, 3, 2, 4, -5, -7, -6, -8, -9, -11, -10, -12, -13, -15, -14, -16] := by
  decide

/-! ### Spin and pin groups of `Cl_{2,0}` -/

/-- The Clifford product of `1 + 2e_1 + 3e_2 + 4e_12` and `5 + 6e_1 + 7e_2 + 8e_12` in `Cl_{2,0}`. -/
example : (fun k => eval ![1, 2, 3, 4, 5, 6, 7, 8] (spinGroupMultiplication 2 0 ℤ k)) =
    ![6, 20, 14, 24] := by
  funext k
  simp only [spinGroupMultiplication, LieGroups.cliffordProductPoly, map_sum, map_mul, eval_C, eval_X]
  revert k; decide

example : (fun k => eval ![1, 2, 3, 4, 5, 6, 7, 8] (pinGroupMultiplication 2 0 ℤ k)) =
    ![6, 20, 14, 24] := by
  funext k
  simp only [pinGroupMultiplication, LieGroups.cliffordProductPoly, map_sum, map_mul, eval_C, eval_X]
  revert k; decide

/-- The Clifford conjugation multiplies `e_∅, e_1, e_2, e_12` by `1, -1, -1, -1`. -/
example (z : CliffordAlgebras 2 0 ℤ) (a : Fin 4) :
    spinGroupInverse 2 0 ℤ z a = (![1, -1, -1, -1] : Fin 4 → ℤ) a * z a := by
  rw [spinGroupInverse, cliffordConjugation_apply]
  congr 1
  revert a
  decide

/-- The signature of `Cl_{2,1}` is `(1, 1, -1)`. -/
example : LieGroups.signature 2 1 ℤ = ![1, 1, -1] := by
  decide

end Catalogue.Tests.UnitaryAndSpinGroups
