import Catalogue.JordanAlgebrasComplexHermitianMatrices

/-! Checks of the definitions of the Jordan algebras `H_n(F[i])` against the records O000230,
M000480, M000726, M000727, M000729, M000728, M001560, M001561, and M001562. The expected values
were computed outside Lean from the records' texts, with complex numbers as pairs, the basis
`E_ii`, then `E_ij + E_ji`, then `i (E_ij - E_ji)` for `i < j`, and the product
`X ∘ Y = (XY + YX) / 2`: the multiplication tables for `n = 2` and `n = 3` over `ℚ`; for `n = 2` at
three elements `x`, `y`, and `z`, the product, the square as the matrix square `xx`, the associator,
the triple product as `(xyz + zyx) / 2`, the quadratic representation as `xyx`, and the trace; the
Hermitian matrices with given coordinates and their determinants for `n = 2` and `n = 3`, whose
imaginary parts vanish; the inverse `det(x)⁻¹ adj(x)` for `n = 2` as rational functions and for
`n = 3` at a point; and the product and the triple product for `n = 3`. -/

namespace Catalogue.Tests.JordanAlgebrasComplexHermitianMatrices

open Catalogue OpenTanuki MvPolynomial Module

example : (List.range 9).map (hermitianPosition 3) =
    [(0, 0, 0), (1, 1, 0), (2, 2, 0), (0, 1, 0), (0, 2, 0), (1, 2, 0), (0, 1, 1), (0, 2, 1),
      (1, 2, 1)] := by
  decide

example : (List.finRange 4).map (fun a => (List.finRange 4).map (fun b => (List.finRange 4).map
    (fun c => JordanAlgebrasComplexHermitianMatrices.tensor 2 ℚ a b c))) =
    ([[[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 1/2, 0], [0, 0, 0, 1/2]],
      [[0, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1/2, 0], [0, 0, 0, 1/2]],
      [[0, 0, 1/2, 0], [0, 0, 1/2, 0], [1, 1, 0, 0], [0, 0, 0, 0]],
      [[0, 0, 0, 1/2], [0, 0, 0, 1/2], [0, 0, 0, 0], [1, 1, 0, 0]]] : List (List (List ℚ))) := by
  decide +kernel

example : (List.finRange 9).map (fun a => (List.finRange 9).map (fun b => (List.finRange 9).map
    (fun c => JordanAlgebrasComplexHermitianMatrices.tensor 3 ℚ a b c))) =
    ([[[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1/2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1/2]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1/2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1/2]],
      [[0, 0, 0, 1/2, 0, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, 1/2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1/2], [0, 0, 0, 0, 0, 0, 0, 1/2, 0]],
      [[0, 0, 0, 0, 1/2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1/2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1/2, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, -1/2], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, -1/2, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, 1/2, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, -1/2], [0, 0, 0, 0, 0, 0, 0, 1/2, 0], [1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, -1/2, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1/2], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, 1/2, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1/2], [0, 0, 0, 0, 0, 0, 0, 0, 1/2], [0, 0, 0, 0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0, -1/2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -1/2, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0, 0]]] : List (List (List ℚ))) := by
  decide +kernel

/-- The element `x`. -/
def x : JordanAlgebrasComplexHermitianMatrices 2 ℚ := ![-1, -1, 2, 2]

/-- The element `y`. -/
def y : JordanAlgebrasComplexHermitianMatrices 2 ℚ := ![3, 3, -2, 2]

/-- The element `z`. -/
def z : JordanAlgebrasComplexHermitianMatrices 2 ℚ := ![-2, 2, -2, 3]

example : StructAlg.equivFun (hermitianMatrixJordanProduct 2 ℚ x y) =
    ![-3, -3, 8, 4] := by
  decide +kernel

example (k : Fin 4) : eval x (hermitianMatrixJordanSquaring 2 ℚ k) =
    (![9, 9, -4, -4] : Fin 4 → ℚ) k := by
  refine (StructAlg.eval_diagonalPolynomial_mul x k).trans (congrFun ?_ k)
  decide +kernel

example : StructAlg.equivFun (hermitianMatrixJordanAssociator 2 ℚ x y z) =
    ![0, 0, -20, -20] := by
  decide +kernel

example : StructAlg.equivFun (hermitianMatrixJordanTripleProduct 2 ℚ x y z) =
    ![2, -10, 30, 7] := by
  decide +kernel

example (k : Fin 4) : eval (Fin.append x y) (hermitianMatrixJordanQuadraticRepresentation 2 ℚ k) =
    (![27, 27, 2, -26] : Fin 4 → ℚ) k := by
  rw [show (![27, 27, 2, -26] : Fin 4 → ℚ) =
    StructAlg.equivFun ((2 : ℚ) • (x * (x * y)) - x * x * y) by decide +kernel]
  exact StructAlg.eval_quadraticRepresentationPolynomial x y k

example : hermitianMatrixJordanTrace 2 ℚ x = ![-2] := by
  decide +kernel

/-! The Hermitian matrices with coordinates `x` for `n = 2` and `n = 3`, their determinants, and
the inverse for `n = 2`, which is `((x_1, -x_2 - i x_3), (-x_2 + i x_3, x_0)) / D` with
`D := x_0 x_1 - x_2^2 - x_3^2`. -/

private theorem toMatrix_two (R : Type*) [CommRing R] (x : Fin 4 → R) :
    JordanAlgebrasComplexHermitianMatrices.toMatrix 2 R x =
      !![⟨x 0, 0⟩, ⟨x 2, x 3⟩; ⟨x 2, -x 3⟩, ⟨x 1, 0⟩] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [JordanAlgebrasComplexHermitianMatrices.toMatrix,
      Fintype.linearCombination_apply, JordanAlgebrasComplexHermitianMatrices.basisMatrix,
      JordanAlgebrasComplexHermitianMatrices.unit, hermitianBasisMatrix, Fin.sum_univ_succ,
      QuadraticAlgebra.ext_iff, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private theorem toMatrix_three (R : Type*) [CommRing R] (x : Fin 9 → R) :
    JordanAlgebrasComplexHermitianMatrices.toMatrix 3 R x =
      !![⟨x 0, 0⟩, ⟨x 3, x 6⟩, ⟨x 4, x 7⟩;
        ⟨x 3, -x 6⟩, ⟨x 1, 0⟩, ⟨x 5, x 8⟩;
        ⟨x 4, -x 7⟩, ⟨x 5, -x 8⟩, ⟨x 2, 0⟩] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [JordanAlgebrasComplexHermitianMatrices.toMatrix,
      Fintype.linearCombination_apply, JordanAlgebrasComplexHermitianMatrices.basisMatrix,
      JordanAlgebrasComplexHermitianMatrices.unit, hermitianBasisMatrix, Fin.sum_univ_succ,
      QuadraticAlgebra.ext_iff, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

example (F : Type*) [Field F] : hermitianMatrixJordanDeterminant 2 F 0 =
    X 0 * X 1 - X 2 ^ 2 - X 3 ^ 2 := by
  rw [hermitianMatrixJordanDeterminant, toMatrix_two, Matrix.det_fin_two_of]
  simp
  ring

example (F : Type*) [Field F] :
    (JordanAlgebrasComplexHermitianMatrices.toMatrix 2 (MvPolynomial (Fin 4) F) fun a => X a).det.im
      = 0 := by
  rw [toMatrix_two, Matrix.det_fin_two_of]
  simp
  ring

example (F : Type*) [Field F] : hermitianMatrixJordanDeterminant 3 F 0 =
    X 0 * X 1 * X 2 - X 0 * X 5 ^ 2 - X 0 * X 8 ^ 2 - X 1 * X 4 ^ 2 - X 1 * X 7 ^ 2 - X 2 * X 3 ^ 2 - X 2 * X 6 ^ 2 + 2 * X 3 * X 4 * X 5 + 2 * X 3 * X 7 * X 8 - 2 * X 4 * X 6 * X 8 + 2 * X 5 * X 6 * X 7 := by
  rw [hermitianMatrixJordanDeterminant, toMatrix_three]
  simp [Matrix.det_fin_three]
  ring

example (F : Type*) [Field F] :
    (JordanAlgebrasComplexHermitianMatrices.toMatrix 3 (MvPolynomial (Fin 9) F) fun a => X a).det.im
      = 0 := by
  rw [toMatrix_three]
  simp [Matrix.det_fin_three]
  ring

example (F : Type*) [Field F] :
    let v := StraightLine.Division.vars 4 F
    let D := v 0 * v 1 - v 2 * v 2 - v 3 * v 3
    hermitianMatrixJordanInverse 2 F = ![v 1 / D, v 0 / D, -v 2 / D, -v 3 / D] := by
  intro v D
  funext c
  rw [hermitianMatrixJordanInverse, JordanAlgebrasComplexHermitianMatrices.inverseOf]
  dsimp only
  rw [toMatrix_two, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of]
  fin_cases c <;>
    simp (config := { decide := true }) [JordanAlgebrasComplexHermitianMatrices.coord,
      JordanAlgebrasComplexHermitianMatrices.component, hermitianCoord, hermitianPosition,
      upperPairs, Fin.sum_univ_succ, v, D, div_eq_inv_mul] <;>
    exact Or.inl (by ring)

/-! For `n = 3` at `x := (3, 4, -1, -1, -1, 1, -2, -3, 2)`: the determinant `-44`, the inverse
through `inverseOf`, of which the inverse map is the value at the generic point, and the product
and the triple product at three elements `x'`, `y'`, and `z'`. -/

example : ((JordanAlgebrasComplexHermitianMatrices.toMatrix 3 ℚ
    ![3, 4, -1, -1, -1, 1, -2, -3, 2]).det.re = -44) ∧
    JordanAlgebrasComplexHermitianMatrices.inverseOf 3 ℚ ![3, 4, -1, -1, -1, 1, -2, -3, 2] =
      ![9/44, 13/44, -7/44, 2/11, -7/44, -1/11, 3/44, -2/11, 5/44] := by
  decide +kernel

/-- The element `x'`. -/
def x' : JordanAlgebrasComplexHermitianMatrices 3 ℚ := ![-2, 2, 2, -2, -2, -3, 1, 3, -2]

/-- The element `y'`. -/
def y' : JordanAlgebrasComplexHermitianMatrices 3 ℚ := ![2, -1, -3, 0, -2, 3, 2, 1, -3]

/-- The element `z'`. -/
def z' : JordanAlgebrasComplexHermitianMatrices 3 ℚ := ![-1, 3, -2, -3, 3, 3, 3, 3, -1]

example : StructAlg.equivFun (hermitianMatrixJordanProduct 3 ℚ x' y') = ![5, -3, -2, -13/2, 3/2, 35/2, -3/2, 0, 0] := by
  decide +kernel

example : StructAlg.equivFun (hermitianMatrixJordanTripleProduct 3 ℚ x' y' z') =
    ![43, 48, 43, -19/2, -15, -33/2, 5/2, 3, -50] := by
  decide +kernel

end Catalogue.Tests.JordanAlgebrasComplexHermitianMatrices
