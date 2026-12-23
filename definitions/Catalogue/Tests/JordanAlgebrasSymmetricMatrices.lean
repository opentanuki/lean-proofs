import Catalogue.JordanAlgebrasSymmetricMatrices

/-! Checks of the definitions of the Jordan algebras `Sym_n(F)^+` against the records O000228,
M000478, M000718, M000719, M000721, M000720, M001554, M001555, and M001556. The expected values
were computed outside Lean from the records' texts, with the basis `E_ii`, then `E_ij + E_ji` for
`i < j`, and the product `X ∘ Y = (XY + YX) / 2`: the positions for `n = 3`, the multiplication
tables for `n = 2` and `n = 3` over `ℚ`; for `n = 3` at three elements `x`, `y`, and `z`, the
product, the square as the matrix square `xx`, the associator, the triple product as
`(xyz + zyx) / 2`, the quadratic representation as `xyx`, and the trace; the determinant for `n = 2`
and `n = 3` as a polynomial; and the inverse `det(x)⁻¹ adj(x)` for `n = 2` as rational functions
and for `n = 3` at a point. -/

namespace Catalogue.Tests.JordanAlgebrasSymmetricMatrices

open Catalogue OpenTanuki MvPolynomial Module

/-- `2` is invertible in `ℚ`. -/
instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

example : (List.range 6).map (hermitianPosition 3) =
    [(0, 0, 0), (1, 1, 0), (2, 2, 0), (0, 1, 0), (0, 2, 0), (1, 2, 0)] := by
  decide

example : (List.finRange 3).map (fun a => (List.finRange 3).map (fun b => (List.finRange 3).map
    (fun c => JordanAlgebrasSymmetricMatrices.tensor 2 ℚ a b c))) =
    ([[[1, 0, 0], [0, 0, 0], [0, 0, 1/2]],
      [[0, 0, 0], [0, 1, 0], [0, 0, 1/2]],
      [[0, 0, 1/2], [0, 0, 1/2], [1, 1, 0]]] : List (List (List ℚ))) := by
  decide +kernel

example : (List.finRange 6).map (fun a => (List.finRange 6).map (fun b => (List.finRange 6).map
    (fun c => JordanAlgebrasSymmetricMatrices.tensor 3 ℚ a b c))) =
    ([[[1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1/2]],
      [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 1/2]],
      [[0, 0, 0, 1/2, 0, 0], [0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1/2], [0, 0, 0, 0, 1/2, 0]],
      [[0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 1/2], [1, 0, 1, 0, 0, 0], [0, 0, 0, 1/2, 0, 0]],
      [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1/2], [0, 0, 0, 0, 0, 1/2], [0, 0, 0, 0, 1/2, 0], [0, 0, 0, 1/2, 0, 0], [0, 1, 1, 0, 0, 0]]] : List (List (List ℚ))) := by
  decide +kernel

/-- The element `x`. -/
def x : JordanAlgebrasSymmetricMatrices 3 ℚ := ![1, -3, 3, 0, -1, 0]

/-- The element `y`. -/
def y : JordanAlgebrasSymmetricMatrices 3 ℚ := ![1, 3, -2, 1, -2, 2]

/-- The element `z`. -/
def z : JordanAlgebrasSymmetricMatrices 3 ℚ := ![-1, 0, -3, 2, -3, 0]

example : StructAlg.equivFun (symmetricMatrixJordanProduct 3 ℚ x y) =
    ![3, -9, -4, -2, -7/2, -1/2] := by
  decide +kernel

example (k : Fin 6) : eval x (symmetricMatrixJordanSquaring 3 ℚ k) =
    (![2, 9, 10, 0, -4, 0] : Fin 6 → ℚ) k := by
  refine (StructAlg.eval_diagonalPolynomial_mul x k).trans (congrFun ?_ k)
  decide +kernel

example : StructAlg.equivFun (symmetricMatrixJordanAssociator 3 ℚ x y z) =
    ![4, 2, -6, -7, 5/2, 1/2] := by
  decide +kernel

example : StructAlg.equivFun (symmetricMatrixJordanTripleProduct 3 ℚ x y z) =
    ![-5, -6, 33, 9/2, 10, 13/2] := by
  decide +kernel

example (k : Fin 6) : eval (Fin.append x y) (symmetricMatrixJordanQuadraticRepresentation 3 ℚ k) =
    (![3, 27, -5, 3, -3, -15] : Fin 6 → ℚ) k := by
  rw [show (![3, 27, -5, 3, -3, -15] : Fin 6 → ℚ) =
    StructAlg.equivFun ((2 : ℚ) • (x * (x * y)) - x * x * y) by decide +kernel]
  exact StructAlg.eval_quadraticRepresentationPolynomial x y k

example : symmetricMatrixJordanTrace 3 ℚ x = ![1] := by
  decide +kernel

/-! The symmetric matrices with coordinates `x` for `n = 2` and `n = 3`, their determinants, and
the inverse for `n = 2`, which is `((x_1, -x_2), (-x_2, x_0)) / (x_0 x_1 - x_2^2)`. -/

private theorem toMatrix_two (R : Type*) [CommRing R] (x : Fin 3 → R) :
    JordanAlgebrasSymmetricMatrices.toMatrix 2 R x = !![x 0, x 2; x 2, x 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [JordanAlgebrasSymmetricMatrices.toMatrix,
      Fintype.linearCombination_apply, JordanAlgebrasSymmetricMatrices.basisMatrix,
      hermitianBasisMatrix, Fin.sum_univ_succ]

private theorem toMatrix_three (R : Type*) [CommRing R] (x : Fin 6 → R) :
    JordanAlgebrasSymmetricMatrices.toMatrix 3 R x =
      !![x 0, x 3, x 4; x 3, x 1, x 5; x 4, x 5, x 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [JordanAlgebrasSymmetricMatrices.toMatrix,
      Fintype.linearCombination_apply, JordanAlgebrasSymmetricMatrices.basisMatrix,
      hermitianBasisMatrix, Fin.sum_univ_succ]

example (F : Type*) [Field F] [Invertible (2 : F)] : symmetricMatrixJordanDeterminant 2 F 0 =
    X 0 * X 1 - X 2 ^ 2 := by
  rw [symmetricMatrixJordanDeterminant, toMatrix_two, Matrix.det_fin_two_of]
  ring

example (F : Type*) [Field F] [Invertible (2 : F)] : symmetricMatrixJordanDeterminant 3 F 0 =
    X 0 * X 1 * X 2 - X 0 * X 5 ^ 2 - X 1 * X 4 ^ 2 - X 2 * X 3 ^ 2 + 2 * X 3 * X 4 * X 5 := by
  rw [symmetricMatrixJordanDeterminant, toMatrix_three]
  simp [Matrix.det_fin_three]
  ring

example (F : Type*) [Field F] [Invertible (2 : F)] :
    let v := StraightLine.Division.vars 3 F
    let D := v 0 * v 1 - v 2 * v 2
    symmetricMatrixJordanInverse 2 F = ![v 1 / D, v 0 / D, -v 2 / D] := by
  intro v D
  funext c
  rw [symmetricMatrixJordanInverse, JordanAlgebrasSymmetricMatrices.inverseOf]
  dsimp only
  rw [toMatrix_two, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of]
  fin_cases c <;>
    simp (config := { decide := true }) [JordanAlgebrasSymmetricMatrices.coord, hermitianCoord,
      hermitianPosition, upperPairs, Fin.sum_univ_succ, v, D, div_eq_inv_mul]

/-! The inverse for `n = 3` at `x := (1, -1, 3, 4, 2, 1)`, the matrix
`((1, 4, 2), (4, -1, 1), (2, 1, 3))`, through `inverseOf`, of which the inverse map is the value at
the generic point. -/

example : JordanAlgebrasSymmetricMatrices.inverseOf 3 ℚ ![1, -1, 3, 4, 2, 1] = ![1/8, 1/32, 17/32, 5/16, -3/16, -7/32] := by
  decide +kernel

end Catalogue.Tests.JordanAlgebrasSymmetricMatrices
