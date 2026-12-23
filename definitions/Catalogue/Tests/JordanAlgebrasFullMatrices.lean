import Catalogue.JordanAlgebrasFullMatrices

/-! Checks of the definitions of the Jordan algebras `M_n(F)^+` against the records O000229,
M000479, M000722, M000723, M000725, and M000724 over `ℚ`. The expected values were computed outside
Lean from the records' texts, with the basis of matrix units `E_ij` in lexicographic order and the
product `X ∘ Y = (XY + YX) / 2`: the multiplication tables for `n = 2` and `n = 3`, and, for `n = 3`
at three elements `x`, `y`, and `z`, the product, the square as the matrix square `xx`, the
associator, the triple product as `(xyz + zyx) / 2`, and the quadratic representation as `xyx`. -/

namespace Catalogue.Tests.JordanAlgebrasFullMatrices

open Catalogue OpenTanuki MvPolynomial Module

/-- `2` is invertible in `ℚ`. -/
instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

example : (List.finRange 4).map (fun a => (List.finRange 4).map (fun b => (List.finRange 4).map
    (fun c => JordanAlgebrasFullMatrices.tensor 2 ℚ a b c))) =
    ([[[1, 0, 0, 0], [0, 1/2, 0, 0], [0, 0, 1/2, 0], [0, 0, 0, 0]],
      [[0, 1/2, 0, 0], [0, 0, 0, 0], [1/2, 0, 0, 1/2], [0, 1/2, 0, 0]],
      [[0, 0, 1/2, 0], [1/2, 0, 0, 1/2], [0, 0, 0, 0], [0, 0, 1/2, 0]],
      [[0, 0, 0, 0], [0, 1/2, 0, 0], [0, 0, 1/2, 0], [0, 0, 0, 1]]] : List (List (List ℚ))) := by
  decide +kernel

example : (List.finRange 9).map (fun a => (List.finRange 9).map (fun b => (List.finRange 9).map
    (fun c => JordanAlgebrasFullMatrices.tensor 3 ℚ a b c))) =
    ([[[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1/2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1/2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 1/2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [1/2, 0, 0, 0, 1/2, 0, 0, 0, 0], [0, 1/2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1/2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 1/2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [1/2, 0, 0, 0, 0, 0, 0, 0, 1/2], [0, 1/2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1/2, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 1/2, 0, 0, 0, 0, 0], [1/2, 0, 0, 0, 1/2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1/2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1/2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1/2, 0, 0, 0, 1/2], [0, 0, 0, 0, 0, 1/2, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1/2, 0], [1/2, 0, 0, 0, 0, 0, 0, 0, 1/2], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1/2, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1/2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 1/2, 0, 0, 0, 1/2], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1/2, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1/2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1]]] : List (List (List ℚ))) := by
  decide +kernel

/-- The element `x`. -/
def x : JordanAlgebrasFullMatrices 3 ℚ := ![0, 3, 1, 3, 3, 0, 0, 1, 3]

/-- The element `y`. -/
def y : JordanAlgebrasFullMatrices 3 ℚ := ![1, -2, -2, 3, 1, 0, 2, 1, 3]

/-- The element `z`. -/
def z : JordanAlgebrasFullMatrices 3 ℚ := ![-2, -3, 0, -1, -2, -3, 1, 3, 2]

example : StructAlg.equivFun (matrixJordanProduct 3 ℚ x y) =
    ![5/2, -1/2, -1, 15/2, 9/2, -3/2, 6, 8, 10] := by
  decide +kernel

example (k : Fin 9) : eval x (matrixJordanSquaring 3 ℚ k) =
    (![9, 10, 3, 9, 18, 3, 3, 6, 9] : Fin 9 → ℚ) k := by
  refine (StructAlg.eval_diagonalPolynomial_mul x k).trans (congrFun ?_ k)
  decide +kernel

example : StructAlg.equivFun (matrixJordanAssociator 3 ℚ x y z) =
    ![-3/2, 39/4, 15/2, 7, 29/4, -23/4, 13/2, -3/4, -23/4] := by
  decide +kernel

example : StructAlg.equivFun (matrixJordanTripleProduct 3 ℚ x y z) =
    ![-10, -29, -5/2, -18, -103/2, -37/2, -2, 47/2, 16] := by
  decide +kernel

example (k : Fin 9) : eval (Fin.append x y) (matrixJordanQuadraticRepresentation 3 ℚ k) =
    (![12, 48, 20, -9, 21, -6, 12, 48, 36] : Fin 9 → ℚ) k := by
  rw [show (![12, 48, 20, -9, 21, -6, 12, 48, 36] : Fin 9 → ℚ) =
    StructAlg.equivFun ((2 : ℚ) • (x * (x * y)) - x * x * y) by decide +kernel]
  exact StructAlg.eval_quadraticRepresentationPolynomial x y k

end Catalogue.Tests.JordanAlgebrasFullMatrices
