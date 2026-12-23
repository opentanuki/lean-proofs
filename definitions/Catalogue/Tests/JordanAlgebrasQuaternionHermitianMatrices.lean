import Catalogue.JordanAlgebrasQuaternionHermitianMatrices

/-! Checks of the definitions of the Jordan algebras `H_n(ℍ[F])` against the records O000411,
M001626, M001627, M001628, M001629, M001630, and M001631. The expected values were computed outside
Lean from the records' texts, with quaternions as 4-tuples, the basis `E_pp`, then
`u E_pq + ū E_qp` for `u = 1, i, j, k` in turn and `p < q`, and the product
`X ∘ Y = (XY + YX) / 2`: the multiplication table for `n = 2` and five of its rows for `n = 3`
over `ℚ`; for `n = 2` at two elements `x` and `y`, the product, the square as the matrix square `xx`, the quadratic
representation as `xyx`, and the trace; the Moore determinant, from its permutation and cycle
formula, of two integer Hermitian matrices of sizes `2` and `3`, whose squares are the
determinants of their complex adjoint matrices; the determinant polynomial for `n = 3` at a
point, whose square is again the determinant of the complex adjoint matrix; and, for `n = 2`, the
Hermitian matrix with given
coordinates, the determinant `x_0 x_1 - x_2^2 - x_3^2 - x_4^2 - x_5^2`, and the inverse
`((x_1, -q), (-q̄, x_0)) / det(x)`. -/

namespace Catalogue.Tests.JordanAlgebrasQuaternionHermitianMatrices

open Catalogue OpenTanuki Finset MvPolynomial Module Quaternion
open JordanAlgebrasQuaternionHermitianMatrices

example : (List.finRange 6).map (fun a => (List.finRange 6).map (fun b => (List.finRange 6).map
    (fun c => JordanAlgebrasQuaternionHermitianMatrices.tensor 2 ℚ a b c))) =
    ([[[1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 1/2, 0, 0, 0], [0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 1/2]],
      [[0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1/2, 0, 0, 0], [0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 1/2]],
      [[0, 0, 1/2, 0, 0, 0], [0, 0, 1/2, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 1/2, 0, 0], [0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 1/2], [0, 0, 0, 0, 0, 1/2], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0]]] : List (List (List ℚ))) := by
  decide +kernel

/-! The rows of the multiplication table for `n = 3` of the basis elements `E_22`, `E_12 + E_21`,
`i E_13 - i E_31`, `j E_12 - j E_21`, and `k E_23 - k E_32`. -/

example : (List.finRange 15).map (fun b => (List.finRange 15).map
    (fun c => JordanAlgebrasQuaternionHermitianMatrices.tensor 3 ℚ 1 b c)) =
    ([[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2]] : List (List ℚ)) := by
  decide +kernel

example : (List.finRange 15).map (fun b => (List.finRange 15).map
    (fun c => JordanAlgebrasQuaternionHermitianMatrices.tensor 3 ℚ 3 b c)) =
    ([[0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0]] : List (List ℚ)) := by
  decide +kernel

example : (List.finRange 15).map (fun b => (List.finRange 15).map
    (fun c => JordanAlgebrasQuaternionHermitianMatrices.tensor 3 ℚ 7 b c)) =
    ([[0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1/2, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1/2, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0]] : List (List ℚ)) := by
  decide +kernel

example : (List.finRange 15).map (fun b => (List.finRange 15).map
    (fun c => JordanAlgebrasQuaternionHermitianMatrices.tensor 3 ℚ 9 b c)) =
    ([[0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1/2, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1/2, 0],
      [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, -1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, -1/2, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0]] : List (List ℚ)) := by
  decide +kernel

example : (List.finRange 15).map (fun b => (List.finRange 15).map
    (fun c => JordanAlgebrasQuaternionHermitianMatrices.tensor 3 ℚ 14 b c)) =
    ([[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1/2, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1/2, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, -1/2, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, -1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] : List (List ℚ)) := by
  decide +kernel

/-! The product, squaring, the quadratic representation, and the trace for `n = 2`. -/

/-- The element `x`. -/
def x : JordanAlgebrasQuaternionHermitianMatrices 2 ℚ := ![2, -3, 1, -2, 3, 1]

/-- The element `y`. -/
def y : JordanAlgebrasQuaternionHermitianMatrices 2 ℚ := ![-2, 3, 2, 2, 1, 2]

example : StructAlg.equivFun (quaternionHermitianMatrixJordanProduct 2 ℚ x y) =
    ![-1, -6, -1/2, -2, 1, -1/2] := by
  decide +kernel

example (k : Fin 6) : eval x (quaternionHermitianMatrixJordanSquaring 2 ℚ k) =
    (![19, 24, -1, 2, -3, -1] : Fin 6 → ℚ) k := by
  refine (StructAlg.eval_diagonalPolynomial_mul x k).trans (congrFun ?_ k)
  decide +kernel

example (k : Fin 6) : eval (Fin.append x y) (quaternionHermitianMatrixJordanQuadraticRepresentation 2 ℚ k) =
    (![49, -21, -49, -28, -42, -49] : Fin 6 → ℚ) k := by
  rw [show (![49, -21, -49, -28, -42, -49] : Fin 6 → ℚ) =
    StructAlg.equivFun ((2 : ℚ) • (x * (x * y)) - x * x * y) by decide +kernel]
  exact StructAlg.eval_quadraticRepresentationPolynomial x y k

example : quaternionHermitianMatrixJordanTrace 2 ℚ x = ![-1] := by
  decide +kernel

/-! The Moore determinant of two integer Hermitian matrices. -/

example : mooreDet (R := ℤ) !![⟨3, 0, 0, 0⟩, ⟨1, 2, -1, 1⟩; ⟨1, -2, 1, -1⟩, ⟨-2, 0, 0, 0⟩] = -13 := by
  decide +kernel

example : mooreDet (R := ℤ) !![⟨2, 0, 0, 0⟩, ⟨1, 1, 0, -1⟩, ⟨0, 2, 1, 1⟩; ⟨1, -1, 0, 1⟩, ⟨-1, 0, 0, 0⟩, ⟨3, 0, -1, 2⟩; ⟨0, -2, -1, -1⟩, ⟨3, 0, 1, -2⟩, ⟨1, 0, 0, 0⟩] = -29 := by
  decide +kernel

/-! For `n = 2`: the Moore determinant of a `2 × 2` matrix, the Hermitian matrix with coordinates
`x`, its determinant, and its inverse. -/

private theorem mooreDet_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) ℍ[R]) :
    mooreDet M = (M 0 0).re * (M 1 1).re - (M 0 1 * M 1 0).re := by
  have huniv : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have h1 : univ.filter (IsCycleMin (1 : Equiv.Perm (Fin 2))) = univ := by decide
  have h2 : univ.filter (IsCycleMin (Equiv.swap (0 : Fin 2) 1)) = {0} := by decide
  have hl1 : ∀ i, cycleLength (1 : Equiv.Perm (Fin 2)) i = 1 := by decide
  have hl2 : cycleLength (Equiv.swap (0 : Fin 2) 1) 0 = 2 := by decide
  have hs : (Equiv.swap (0 : Fin 2) 1 ^ 2) 0 = 0 := by decide
  rw [mooreDet, huniv, sum_pair (by decide), h1, h2]
  simp [cycleProduct, hl1, hl2, hs, Fin.prod_univ_two, List.range_succ]
  ring

private theorem toMatrix_two (R : Type*) [CommRing R] (x : Fin 6 → R) :
    JordanAlgebrasQuaternionHermitianMatrices.toMatrix 2 R x =
      !![⟨x 0, 0, 0, 0⟩, ⟨x 2, x 3, x 4, x 5⟩; ⟨x 2, -x 3, -x 4, -x 5⟩, ⟨x 1, 0, 0, 0⟩] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [JordanAlgebrasQuaternionHermitianMatrices.toMatrix,
      Fintype.linearCombination_apply, JordanAlgebrasQuaternionHermitianMatrices.basisMatrix,
      JordanAlgebrasQuaternionHermitianMatrices.unit, hermitianBasisMatrix, Fin.sum_univ_succ,
      QuaternionAlgebra.ext_iff]

/-! The determinant polynomial for `n = 3` at a point, through `mooreDet_map` and `toMatrix_map`. -/

example : eval (![2, -1, 3, 1, 0, -2, 2, 1, -1, -1, 3, 1, 1, -2, 2] : Fin 15 → ℚ) (quaternionHermitianMatrixJordanDeterminant 3 ℚ 0) =
    -65 := by
  rw [quaternionHermitianMatrixJordanDeterminant, mooreDet_map, toMatrix_map]
  simp only [eval_X]
  decide +kernel

example (F : Type*) [Field F] : quaternionHermitianMatrixJordanDeterminant 2 F 0 =
    X 0 * X 1 - X 2 ^ 2 - X 3 ^ 2 - X 4 ^ 2 - X 5 ^ 2 := by
  rw [quaternionHermitianMatrixJordanDeterminant, toMatrix_two, mooreDet_two]
  simp
  ring

example (F : Type*) [Field F] :
    let v := StraightLine.Division.vars 6 F
    let D := v 0 * v 1 - v 2 ^ 2 - v 3 ^ 2 - v 4 ^ 2 - v 5 ^ 2
    quaternionHermitianMatrixJordanInverse 2 F =
      ![v 1 / D, v 0 / D, -v 2 / D, -v 3 / D, -v 4 / D, -v 5 / D] := by
  intro v D
  have hχ : mooreDet ((Polynomial.X : Polynomial (StraightLine.Division.RatFun 6 F)) •
      (1 : Matrix (Fin 2) (Fin 2) ℍ[Polynomial (StraightLine.Division.RatFun 6 F)]) -
      JordanAlgebrasQuaternionHermitianMatrices.toMatrix 2 _ fun a => Polynomial.C (v a)) =
      Polynomial.X ^ 2 - Polynomial.C (v 0 + v 1) * Polynomial.X + Polynomial.C D := by
    rw [toMatrix_two, mooreDet_two]
    simp [D]
    ring
  have hD : mooreDet (JordanAlgebrasQuaternionHermitianMatrices.toMatrix 2 _ v) = D := by
    rw [toMatrix_two, mooreDet_two]
    simp [D]
    ring
  funext c
  rw [quaternionHermitianMatrixJordanInverse]
  dsimp only
  rw [hχ, hD, toMatrix_two]
  fin_cases c <;>
    simp (config := { decide := true }) [JordanAlgebrasQuaternionHermitianMatrices.coord,
      JordanAlgebrasQuaternionHermitianMatrices.component, hermitianCoord, hermitianPosition,
      upperPairs, Fin.sum_univ_succ, Finset.sum_range_succ, Matrix.one_apply,
      Polynomial.coeff_C, div_eq_inv_mul, v] <;>
    ring

end Catalogue.Tests.JordanAlgebrasQuaternionHermitianMatrices
