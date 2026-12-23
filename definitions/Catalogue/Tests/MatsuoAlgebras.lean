import Catalogue.MatsuoAlgebras

/-! Checks of the definitions of the Matsuo algebras `M_η(Γ)` against the records O000223,
M000473, M000708, and M000709 over `ℚ`. The expected values were computed outside Lean from the
record's products `a_p a_p = a_p`, `a_p a_q = (η/2)(a_p + a_q - a_r)` for collinear `p ≠ q` with
third point `r`, and `a_p a_q = 0` otherwise. The checks cover the algebra `3C(η)` of a single line
for `η = 1/32` (the Norton-Sakuma algebra `3C`), with its multiplication table and the record's
statement that the sum of the three axes multiplies each axis by `1 + η`, and the Fischer space of
the six transpositions of `S_4`, numbered `(12), (13), (14), (23), (24), (34)`, whose four lines are
the transpositions of the subgroups `S_3`, for `η = 1/4`: its multiplication table, which has
noncollinear pairs such as `(12)` and `(34)`, and the product, the square, and the associator at
three elements; and the affine plane of order three, in which every two points are collinear, for
`η = 1/3`: its multiplication table. -/

namespace Catalogue.Tests.MatsuoAlgebras

open Catalogue OpenTanuki Finset MvPolynomial Module MatsuoAlgebras

/-- The Fischer space of the transpositions of `S_3`: one line. -/
def line : PointLineSpace 3 where
  lines := {{0, 1, 2}}
  card_line := by decide
  line_unique := by decide +kernel

/-- `2` is invertible in `ℚ`. -/
instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

/-- The affine plane of order three, the Fischer space of the group `3^2 : 2`: the points
`(i, j) ∈ (ℤ/3)^2`, numbered `3 i + j`, and its twelve lines. -/
def ag : PointLineSpace 9 where
  lines := {{0, 1, 2}, {0, 3, 6}, {0, 4, 8}, {0, 5, 7}, {1, 3, 8}, {1, 4, 7}, {1, 5, 6}, {2, 3, 7}, {2, 4, 6}, {2, 5, 8}, {3, 4, 5}, {6, 7, 8}}
  card_line := by decide +kernel
  line_unique := by decide +kernel

/-- The Fischer space of the transpositions of `S_4`. -/
def s4 : PointLineSpace 6 where
  lines := {{0, 1, 3}, {0, 2, 4}, {1, 2, 5}, {3, 4, 5}}
  card_line := by decide +kernel
  line_unique := by decide +kernel

example : (List.finRange 3).map (fun a => (List.finRange 3).map (fun b => (List.finRange 3).map
    (fun c => MatsuoAlgebras.tensor line ℚ (1/32) a b c))) =
    ([[[1, 0, 0], [1/64, 1/64, -1/64], [1/64, -1/64, 1/64]],
      [[1/64, 1/64, -1/64], [0, 1, 0], [-1/64, 1/64, 1/64]],
      [[1/64, -1/64, 1/64], [-1/64, 1/64, 1/64], [0, 0, 1]]] : List (List (List ℚ))) := by
  decide +kernel

example : ∀ p : Fin 3, StructAlg.equivFun ((StructAlg.equivFun.symm ![1, 1, 1] :
    MatsuoAlgebras line ℚ (1/32)) * StructAlg.equivFun.symm (Pi.single p 1)) =
    (1 + 1/32 : ℚ) • Pi.single p 1 := by
  decide +kernel

example : (List.finRange 6).map (fun a => (List.finRange 6).map (fun b => (List.finRange 6).map
    (fun c => MatsuoAlgebras.tensor s4 ℚ (1/4) a b c))) =
    ([[[1, 0, 0, 0, 0, 0], [1/8, 1/8, 0, -1/8, 0, 0], [1/8, 0, 1/8, 0, -1/8, 0], [1/8, -1/8, 0, 1/8, 0, 0], [1/8, 0, -1/8, 0, 1/8, 0], [0, 0, 0, 0, 0, 0]],
      [[1/8, 1/8, 0, -1/8, 0, 0], [0, 1, 0, 0, 0, 0], [0, 1/8, 1/8, 0, 0, -1/8], [-1/8, 1/8, 0, 1/8, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1/8, -1/8, 0, 0, 1/8]],
      [[1/8, 0, 1/8, 0, -1/8, 0], [0, 1/8, 1/8, 0, 0, -1/8], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0], [-1/8, 0, 1/8, 0, 1/8, 0], [0, -1/8, 1/8, 0, 0, 1/8]],
      [[1/8, -1/8, 0, 1/8, 0, 0], [-1/8, 1/8, 0, 1/8, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 1/8, 1/8, -1/8], [0, 0, 0, 1/8, -1/8, 1/8]],
      [[1/8, 0, -1/8, 0, 1/8, 0], [0, 0, 0, 0, 0, 0], [-1/8, 0, 1/8, 0, 1/8, 0], [0, 0, 0, 1/8, 1/8, -1/8], [0, 0, 0, 0, 1, 0], [0, 0, 0, -1/8, 1/8, 1/8]],
      [[0, 0, 0, 0, 0, 0], [0, 1/8, -1/8, 0, 0, 1/8], [0, -1/8, 1/8, 0, 0, 1/8], [0, 0, 0, 1/8, -1/8, 1/8], [0, 0, 0, -1/8, 1/8, 1/8], [0, 0, 0, 0, 0, 1]]] : List (List (List ℚ))) := by
  decide +kernel

example : (List.finRange 9).map (fun a => (List.finRange 9).map (fun b => (List.finRange 9).map
    (fun c => MatsuoAlgebras.tensor ag ℚ (1/3) a b c))) =
    ([[[1, 0, 0, 0, 0, 0, 0, 0, 0], [1/6, 1/6, -1/6, 0, 0, 0, 0, 0, 0], [1/6, -1/6, 1/6, 0, 0, 0, 0, 0, 0], [1/6, 0, 0, 1/6, 0, 0, -1/6, 0, 0], [1/6, 0, 0, 0, 1/6, 0, 0, 0, -1/6], [1/6, 0, 0, 0, 0, 1/6, 0, -1/6, 0], [1/6, 0, 0, -1/6, 0, 0, 1/6, 0, 0], [1/6, 0, 0, 0, 0, -1/6, 0, 1/6, 0], [1/6, 0, 0, 0, -1/6, 0, 0, 0, 1/6]],
      [[1/6, 1/6, -1/6, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [-1/6, 1/6, 1/6, 0, 0, 0, 0, 0, 0], [0, 1/6, 0, 1/6, 0, 0, 0, 0, -1/6], [0, 1/6, 0, 0, 1/6, 0, 0, -1/6, 0], [0, 1/6, 0, 0, 0, 1/6, -1/6, 0, 0], [0, 1/6, 0, 0, 0, -1/6, 1/6, 0, 0], [0, 1/6, 0, 0, -1/6, 0, 0, 1/6, 0], [0, 1/6, 0, -1/6, 0, 0, 0, 0, 1/6]],
      [[1/6, -1/6, 1/6, 0, 0, 0, 0, 0, 0], [-1/6, 1/6, 1/6, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1/6, 1/6, 0, 0, 0, -1/6, 0], [0, 0, 1/6, 0, 1/6, 0, -1/6, 0, 0], [0, 0, 1/6, 0, 0, 1/6, 0, 0, -1/6], [0, 0, 1/6, 0, -1/6, 0, 1/6, 0, 0], [0, 0, 1/6, -1/6, 0, 0, 0, 1/6, 0], [0, 0, 1/6, 0, 0, -1/6, 0, 0, 1/6]],
      [[1/6, 0, 0, 1/6, 0, 0, -1/6, 0, 0], [0, 1/6, 0, 1/6, 0, 0, 0, 0, -1/6], [0, 0, 1/6, 1/6, 0, 0, 0, -1/6, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1/6, 1/6, -1/6, 0, 0, 0], [0, 0, 0, 1/6, -1/6, 1/6, 0, 0, 0], [-1/6, 0, 0, 1/6, 0, 0, 1/6, 0, 0], [0, 0, -1/6, 1/6, 0, 0, 0, 1/6, 0], [0, -1/6, 0, 1/6, 0, 0, 0, 0, 1/6]],
      [[1/6, 0, 0, 0, 1/6, 0, 0, 0, -1/6], [0, 1/6, 0, 0, 1/6, 0, 0, -1/6, 0], [0, 0, 1/6, 0, 1/6, 0, -1/6, 0, 0], [0, 0, 0, 1/6, 1/6, -1/6, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, -1/6, 1/6, 1/6, 0, 0, 0], [0, 0, -1/6, 0, 1/6, 0, 1/6, 0, 0], [0, -1/6, 0, 0, 1/6, 0, 0, 1/6, 0], [-1/6, 0, 0, 0, 1/6, 0, 0, 0, 1/6]],
      [[1/6, 0, 0, 0, 0, 1/6, 0, -1/6, 0], [0, 1/6, 0, 0, 0, 1/6, -1/6, 0, 0], [0, 0, 1/6, 0, 0, 1/6, 0, 0, -1/6], [0, 0, 0, 1/6, -1/6, 1/6, 0, 0, 0], [0, 0, 0, -1/6, 1/6, 1/6, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0], [0, -1/6, 0, 0, 0, 1/6, 1/6, 0, 0], [-1/6, 0, 0, 0, 0, 1/6, 0, 1/6, 0], [0, 0, -1/6, 0, 0, 1/6, 0, 0, 1/6]],
      [[1/6, 0, 0, -1/6, 0, 0, 1/6, 0, 0], [0, 1/6, 0, 0, 0, -1/6, 1/6, 0, 0], [0, 0, 1/6, 0, -1/6, 0, 1/6, 0, 0], [-1/6, 0, 0, 1/6, 0, 0, 1/6, 0, 0], [0, 0, -1/6, 0, 1/6, 0, 1/6, 0, 0], [0, -1/6, 0, 0, 0, 1/6, 1/6, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1/6, 1/6, -1/6], [0, 0, 0, 0, 0, 0, 1/6, -1/6, 1/6]],
      [[1/6, 0, 0, 0, 0, -1/6, 0, 1/6, 0], [0, 1/6, 0, 0, -1/6, 0, 0, 1/6, 0], [0, 0, 1/6, -1/6, 0, 0, 0, 1/6, 0], [0, 0, -1/6, 1/6, 0, 0, 0, 1/6, 0], [0, -1/6, 0, 0, 1/6, 0, 0, 1/6, 0], [-1/6, 0, 0, 0, 0, 1/6, 0, 1/6, 0], [0, 0, 0, 0, 0, 0, 1/6, 1/6, -1/6], [0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, -1/6, 1/6, 1/6]],
      [[1/6, 0, 0, 0, -1/6, 0, 0, 0, 1/6], [0, 1/6, 0, -1/6, 0, 0, 0, 0, 1/6], [0, 0, 1/6, 0, 0, -1/6, 0, 0, 1/6], [0, -1/6, 0, 1/6, 0, 0, 0, 0, 1/6], [-1/6, 0, 0, 0, 1/6, 0, 0, 0, 1/6], [0, 0, -1/6, 0, 0, 1/6, 0, 0, 1/6], [0, 0, 0, 0, 0, 0, 1/6, -1/6, 1/6], [0, 0, 0, 0, 0, 0, -1/6, 1/6, 1/6], [0, 0, 0, 0, 0, 0, 0, 0, 1]]] : List (List (List ℚ))) := by
  decide +kernel

/-- The element `x`. -/
def x : MatsuoAlgebras s4 ℚ (1/4) := ![0, 0, 3, 1, 3, 3]

/-- The element `y`. -/
def y : MatsuoAlgebras s4 ℚ (1/4) := ![-3, 2, -1, 3, -2, -1]

/-- The element `z`. -/
def z : MatsuoAlgebras s4 ℚ (1/4) := ![-2, 2, -1, 3, -3, 1]

example : StructAlg.equivFun (matsuoAlgebraMultiplication s4 ℚ (1/4) x y) = ![-7/4, 23/8, -39/8, 47/8, -67/8, -19/4] := by
  decide +kernel

example (k : Fin 6) : eval x (matsuoAlgebraSquaring s4 ℚ (1/4) k) =
    (![-9/4, -9/4, 27/2, 1/4, 27/2, 27/2] : Fin 6 → ℚ) k := by
  refine (StructAlg.eval_diagonalPolynomial_mul x k).trans (congrFun ?_ k)
  decide +kernel

example : StructAlg.equivFun (matsuoAlgebraAssociator s4 ℚ (1/4) x y z) =
    ![-11/16, 47/16, 39/16, -15/16, 41/16, -101/16] := by
  decide +kernel

end Catalogue.Tests.MatsuoAlgebras
