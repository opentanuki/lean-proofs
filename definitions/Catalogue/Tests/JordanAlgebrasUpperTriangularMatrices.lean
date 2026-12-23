import Catalogue.JordanAlgebrasUpperTriangularMatrices

/-! Checks of the definitions of the Jordan algebras `T_n(F)^+` against the records O000233,
M000483, M000738, M000739, M000741, and M000740 over `ℚ`. The expected values were computed outside
Lean from the records' texts, with the basis of matrix units `E_ij`, `i ≤ j`, in lexicographic
order and the product `X ∘ Y = (XY + YX) / 2`: the positions for `n = 3`, the multiplication tables
for `n = 2` and `n = 3`, and, for `n = 3` at three elements `x`, `y`, and `z`, the product, the
square as the matrix square `xx`, the associator, the triple product as `(xyz + zyx) / 2`, and the
quadratic representation as `xyx`. -/

namespace Catalogue.Tests.JordanAlgebrasUpperTriangularMatrices

open Catalogue OpenTanuki MvPolynomial Module

/-- `2` is invertible in `ℚ`. -/
instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

example : JordanAlgebrasUpperTriangularMatrices.positions 3 =
    [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)] := by
  decide

example : (List.finRange 3).map (fun a => (List.finRange 3).map (fun b => (List.finRange 3).map
    (fun c => JordanAlgebrasUpperTriangularMatrices.tensor 2 ℚ a b c))) =
    ([[[1, 0, 0], [0, 1/2, 0], [0, 0, 0]],
      [[0, 1/2, 0], [0, 0, 0], [0, 1/2, 0]],
      [[0, 0, 0], [0, 1/2, 0], [0, 0, 1]]] : List (List (List ℚ))) := by
  decide +kernel

example : (List.finRange 6).map (fun a => (List.finRange 6).map (fun b => (List.finRange 6).map
    (fun c => JordanAlgebrasUpperTriangularMatrices.tensor 3 ℚ a b c))) =
    ([[[1, 0, 0, 0, 0, 0], [0, 1/2, 0, 0, 0, 0], [0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
      [[0, 1/2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1/2, 0, 0, 0, 0], [0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
      [[0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 1/2, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0], [0, 1/2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0], [0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1/2, 0]],
      [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 1]]] : List (List (List ℚ))) := by
  decide +kernel

/-- The element `x`. -/
def x : JordanAlgebrasUpperTriangularMatrices 3 ℚ := ![3, -3, 2, 1, 1, 3]

/-- The element `y`. -/
def y : JordanAlgebrasUpperTriangularMatrices 3 ℚ := ![3, 2, 3, -2, 2, -3]

/-- The element `z`. -/
def z : JordanAlgebrasUpperTriangularMatrices 3 ℚ := ![2, -3, -3, -3, -2, -2]

example : StructAlg.equivFun (triangularJordanProduct 3 ℚ x y) =
    ![9, 5/2, 7, -2, 3/2, -9] := by
  decide +kernel

example (k : Fin 6) : eval x (triangularJordanSquaring 3 ℚ k) =
    (![9, -12, 9, 1, 4, 9] : Fin 6 → ℚ) k := by
  refine (StructAlg.eval_diagonalPolynomial_mul x k).trans (congrFun ?_ k)
  decide +kernel

example : StructAlg.equivFun (triangularJordanAssociator 3 ℚ x y z) =
    ![0, 45/4, -1/2, 0, 5/4, 0] := by
  decide +kernel

example : StructAlg.equivFun (triangularJordanTripleProduct 3 ℚ x y z) =
    ![18, -71/2, 2, 6, 6, 18] := by
  decide +kernel

example (k : Fin 6) : eval (Fin.append x y) (triangularJordanQuadraticRepresentation 3 ℚ k) =
    (![27, -15, 21, -2, -5, -27] : Fin 6 → ℚ) k := by
  rw [show (![27, -15, 21, -2, -5, -27] : Fin 6 → ℚ) =
    StructAlg.equivFun ((2 : ℚ) • (x * (x * y)) - x * x * y) by decide +kernel]
  exact StructAlg.eval_quadraticRepresentationPolynomial x y k

end Catalogue.Tests.JordanAlgebrasUpperTriangularMatrices
