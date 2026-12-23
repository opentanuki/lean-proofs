import Catalogue.HermitianJordanAlgebrasRankThree

/-! Checks of the definitions of the Jordan algebras `H_3(A)` against the records O000231, M000481,
M000730, M000731, M000733, M000732, M001563, M001564, and M001565 over `ℚ`. The expected values
were computed outside Lean from the records' texts, with the Cayley-Dickson algebras built by the
doubling `(a, b)(c, d) = (ac - d̄ b, da + b c̄)` of record O000006, the basis of record O000231,
and the product `X ∘ Y = (XY + YX) / 2`: the multiplication tables for `m = 1` and `m = 2`, and
two products of basis elements for `m = 4` and three for `m = 8`; for `m = 1` at three
elements `x`, `y`, and `z`, the product, the square, the associator, the triple product, the
quadratic representation, and the trace, and the same maps and the inverse for `m = 4` and the
octonions `m = 8`; the determinant at points for `m = 1, 2, 4, 8`; and the
identity `x ∘ x^# = det(x) I` of the adjoint `x^# = x^2 - tr(x) x + σ(x) I`, from which the inverse
`x^# / det(x)` is formed, at points for `m = 4` and the octonions `m = 8`. -/

namespace Catalogue.Tests.HermitianJordanAlgebrasRankThree

open Catalogue OpenTanuki MvPolynomial Module
open HermitianJordanAlgebrasRankThree

example : (List.finRange 6).map (fun a => (List.finRange 6).map (fun b => (List.finRange 6).map
    (fun c => HermitianJordanAlgebrasRankThree.tensor 1 ℚ a b c))) =
    ([[[1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1/2]],
      [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 1/2]],
      [[0, 0, 0, 1/2, 0, 0], [0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1/2], [0, 0, 0, 0, 1/2, 0]],
      [[0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 1/2], [1, 0, 1, 0, 0, 0], [0, 0, 0, 1/2, 0, 0]],
      [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1/2], [0, 0, 0, 0, 0, 1/2], [0, 0, 0, 0, 1/2, 0], [0, 0, 0, 1/2, 0, 0], [0, 1, 1, 0, 0, 0]]] : List (List (List ℚ))) := by
  decide +kernel

example : (List.finRange 9).map (fun a => (List.finRange 9).map (fun b => (List.finRange 9).map
    (fun c => HermitianJordanAlgebrasRankThree.tensor 2 ℚ a b c))) =
    ([[[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1/2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1/2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1/2]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1/2]],
      [[0, 0, 0, 1/2, 0, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1/2], [0, 0, 0, 0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1/2, 0, 0]],
      [[0, 0, 0, 0, 1/2, 0, 0, 0, 0], [0, 0, 0, 0, 1/2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, -1/2], [0, 0, 0, 0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, -1/2, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0, 0, 0, -1/2], [1, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0, 0, 0, 0], [0, 0, 0, 0, -1/2, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1/2], [0, 0, 0, 0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1/2, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 0, 0, 1/2, 0], [0, 0, 0, 0, 0, 1/2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1/2, 0, 0], [0, 0, 0, 1/2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1/2, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1/2], [0, 0, 0, 0, 0, 0, 0, 0, 1/2], [0, 0, 0, 0, 0, 0, 1/2, 0, 0], [0, 0, 0, 0, 0, -1/2, 0, 0, 0], [0, 0, 0, 0, -1/2, 0, 0, 0, 0], [0, 0, 0, 1/2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0, 0]]] : List (List (List ℚ))) := by
  decide +kernel

example : (List.finRange 15).map (fun c => HermitianJordanAlgebrasRankThree.tensor 4 ℚ 4 13 c) =
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0] : List ℚ) := by
  decide +kernel

example : (List.finRange 15).map (fun c => HermitianJordanAlgebrasRankThree.tensor 4 ℚ 9 14 c) =
    ([0, 0, 0, 0, -1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℚ) := by
  decide +kernel

example : (List.finRange 27).map (fun c => HermitianJordanAlgebrasRankThree.tensor 8 ℚ 13 22 c) =
    ([0, 0, 0, 0, -1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℚ) := by
  decide +kernel

example : (List.finRange 27).map (fun c => HermitianJordanAlgebrasRankThree.tensor 8 ℚ 20 26 c) =
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℚ) := by
  decide +kernel

example : (List.finRange 27).map (fun c => HermitianJordanAlgebrasRankThree.tensor 8 ℚ 5 14 c) =
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1/2, 0, 0, 0, 0, 0, 0] : List ℚ) := by
  decide +kernel

/-! The product, squaring, the associator, the triple product, the quadratic representation, and
the trace for `m = 1`. -/

/-- The element `x`. -/
def x : HermitianJordanAlgebrasRankThree 1 ℚ := ![3, -1, 3, -3, -3, 1]

/-- The element `y`. -/
def y : HermitianJordanAlgebrasRankThree 1 ℚ := ![-1, 0, 0, 1, -1, -2]

/-- The element `z`. -/
def z : HermitianJordanAlgebrasRankThree 1 ℚ := ![2, -2, -1, 0, -3, -2]

example : StructAlg.equivFun (hermitianRankThreeJordanProduct 1 ℚ x y) = ![-3, -5, 1, 5, 2, -2] := by
  decide +kernel

example (k : Fin 6) : eval x (hermitianRankThreeJordanSquaring 1 ℚ k) =
    (![27, 11, 19, -9, -21, 11] : Fin 6 → ℚ) k := by
  refine (StructAlg.eval_diagonalPolynomial_mul x k).trans (congrFun ?_ k)
  decide +kernel

example : StructAlg.equivFun (hermitianRankThreeJordanAssociator 1 ℚ x y z) = ![-3, 57/2, -51/2, 27/4, 45/4, -3/2] := by
  decide +kernel

example : StructAlg.equivFun (hermitianRankThreeJordanTripleProduct 1 ℚ x y z) =
    ![-15, 0, 14, -37/2, -13/2, 9] := by
  decide +kernel

example (k : Fin 6) : eval (Fin.append x y) (hermitianRankThreeJordanQuadraticRepresentation 1 ℚ k) =
    (![-45, 7, -9, 3, 27, 7] : Fin 6 → ℚ) k := by
  rw [show (![-45, 7, -9, 3, 27, 7] : Fin 6 → ℚ) =
    StructAlg.equivFun ((2 : ℚ) • (x * (x * y)) - x * x * y) by decide +kernel]
  exact StructAlg.eval_quadraticRepresentationPolynomial x y k

example : hermitianRankThreeJordanTrace 1 ℚ x = ![5] := by
  decide +kernel

/-! Element tests for `m = 4`, through `mul_eq_jordanCoords`, which computes products by the Jordan
product of the Hermitian matrices, at three elements `x4`, `y4`, and `z4`; and the inverse at
`x4` through `inverse`, of which the inverse map is the value at the generic point, checked
against `x ∘ x⁻¹ = I` outside Lean. -/

/-- The element `x4`. -/
def x4 : HermitianJordanAlgebrasRankThree 4 ℚ := ![1, -1, -2, -2, 1, 2, 3, -1, 2, -1, 1, 3, 2, -3, -2]

/-- The element `y4`. -/
def y4 : HermitianJordanAlgebrasRankThree 4 ℚ := ![3, -3, 1, -2, -2, 3, -1, -2, -1, 3, 3, 2, 2, -3, -3]

/-- The element `z4`. -/
def z4 : HermitianJordanAlgebrasRankThree 4 ℚ := ![2, -3, 1, -1, 3, -2, -3, 3, -1, 3, 1, -2, 2, 3, -3]

/-- The products `x4 ∘ y4`, `y4 ∘ z4`, `x4 ∘ z4`, and `x4 ∘ x4`, computed once. -/
private theorem products4 :
    jordanCoords 4 ℚ x4 y4 = ![8, 33, 23, -21/2, -1, -7, 11/2, 6, -9/2, 21/2, 7/2, 0, -11/2, 12, 9/2] ∧ jordanCoords 4 ℚ y4 z4 = ![6, 2, 8, -2, 12, 5, 6, -21/2, -6, 3/2, 1/2, -6, -1, -19/2, 0] ∧
    jordanCoords 4 ℚ x4 z4 = ![-13, -10, -14, -1, -9/2, 13/2, -2, -11, -6, -5, -11/2, 4, 1, -3/2, -4] ∧ jordanCoords 4 ℚ x4 x4 = ![26, 45, 37, 2, 3, -12, 5, 5, 2, 21, 5, -4, -14, 8, 12] := by
  decide +kernel

example : StructAlg.equivFun (hermitianRankThreeJordanProduct 4 ℚ x4 y4) = ![8, 33, 23, -21/2, -1, -7, 11/2, 6, -9/2, 21/2, 7/2, 0, -11/2, 12, 9/2] := by
  rw [hermitianRankThreeJordanProduct, LinearMap.mul_apply', mul_eq_jordanCoords]
  exact products4.1

example (k : Fin 15) : eval x4 (hermitianRankThreeJordanSquaring 4 ℚ k) =
    (![26, 45, 37, 2, 3, -12, 5, 5, 2, 21, 5, -4, -14, 8, 12] : Fin 15 → ℚ) k := by
  exact (StructAlg.eval_diagonalPolynomial_mul x4 k).trans
    (congrFun ((mul_eq_jordanCoords 4 ℚ x4 x4).trans products4.2.2.2) k)

example : StructAlg.equivFun (hermitianRankThreeJordanAssociator 4 ℚ x4 y4 z4) =
    ![31, -133, 102, 67/2, 94, -70, -209/4, 100, -125/2, 121/4, 259/4, -607/4, 38, 189/4, -225/2] := by
  simp only [hermitianRankThreeJordanAssociator, associatorMap_apply, map_sub, mul_eq_jordanCoords]
  change jordanCoords 4 ℚ (jordanCoords 4 ℚ x4 y4) z4 - jordanCoords 4 ℚ x4 (jordanCoords 4 ℚ y4 z4) = _
  rw [products4.1, products4.2.1]
  decide +kernel

example : StructAlg.equivFun (hermitianRankThreeJordanTripleProduct 4 ℚ x4 y4 z4) =
    ![136, -121, 73, -27, 105/2, -36, -27, 113, 129/2, 124, 157/2, -103/2, 120, 61/2, -231/2] := by
  simp only [hermitianRankThreeJordanTripleProduct, jordanTripleMap_apply, map_add, map_sub,
    mul_eq_jordanCoords]
  change jordanCoords 4 ℚ (jordanCoords 4 ℚ x4 y4) z4 + jordanCoords 4 ℚ x4 (jordanCoords 4 ℚ y4 z4) -
    jordanCoords 4 ℚ (jordanCoords 4 ℚ x4 z4) y4 = _
  rw [products4.1, products4.2.1, products4.2.2.1]
  decide +kernel

example (k : Fin 15) : eval (Fin.append x4 y4) (hermitianRankThreeJordanQuadraticRepresentation 4 ℚ k) =
    (![-76, 149, -255, -68, 105, 16, 149, -28, 14, -203, -21, 110, 27, -63, -86] : Fin 15 → ℚ) k := by
  refine (StructAlg.eval_quadraticRepresentationPolynomial x4 y4 k).trans (congrFun ?_ k)
  change StructAlg.equivFun ((2 : ℚ) • (x4 * (x4 * y4)) - x4 * x4 * y4) = _
  simp only [map_sub, map_smul, mul_eq_jordanCoords]
  change (2 : ℚ) • jordanCoords 4 ℚ x4 (jordanCoords 4 ℚ x4 y4) - jordanCoords 4 ℚ (jordanCoords 4 ℚ x4 x4) y4 = _
  rw [products4.1, products4.2.2.2]
  decide +kernel

example : inverse 4 ℚ x4 = ![24, 9, 19, 2, -5, 8, -11, -3, -6, -19, -7, -2, 10, -2, -8] := by
  decide +kernel

/-! Element tests for `m = 8`, through `mul_eq_jordanCoords`, which computes products by the Jordan
product of the Hermitian matrices, at three elements `x8`, `y8`, and `z8`; and the inverse at
`x8` through `inverse`, of which the inverse map is the value at the generic point, checked
against `x ∘ x⁻¹ = I` outside Lean. -/

/-- The element `x8`. -/
def x8 : HermitianJordanAlgebrasRankThree 8 ℚ := ![-3, -1, 3, -2, 1, -1, 3, 3, -3, 1, 2, 1, 2, -3, 2, 1, 2, -1, 2, 2, 1, 1, -2, -3, -3, -3, 1]

/-- The element `y8`. -/
def y8 : HermitianJordanAlgebrasRankThree 8 ℚ := ![-2, -3, -2, 2, 1, -2, 1, 2, 2, -1, 2, -2, 1, -3, -3, 2, -3, -2, -3, -2, -1, -1, -3, 2, 2, -3, 2]

/-- The element `z8`. -/
def z8 : HermitianJordanAlgebrasRankThree 8 ℚ := ![3, 3, 3, -3, -3, 2, 1, 3, 3, -1, -1, 2, 3, 3, 1, -2, -2, -3, -1, -3, 2, -1, -1, 3, -2, 3, 2]

/-- The products `x8 ∘ y8`, `y8 ∘ z8`, `x8 ∘ z8`, and `x8 ∘ x8`, computed once. -/
private theorem products8 :
    jordanCoords 8 ℚ x8 y8 = ![6, 7, -12, 7, -9, 19, -21/2, -3/2, -11/2, -5/2, -32, 11, 2, -5/2, 3/2, -19, -15/2, 5, 9/2, 15/2, -13/2, -19/2, 20, 9, 19, -5, 1/2] ∧ jordanCoords 8 ℚ y8 z8 = ![-9, -5, -3, 27/2, 17/2, -16, -5/2, -14, 9, 6, 27/2, -37/2, 5/2, -8, -3/2, 14, -41/2, 3/2, -2, -3, 5, 25, -15, -10, 20, -45/2, 1] ∧
    jordanCoords 8 ℚ x8 z8 = ![-12, -15, -8, 15, 5, -19/2, 21/2, -12, -25/2, 6, 5/2, 3/2, 3, -9, 14, -2, 45/2, -15/2, -9/2, -5/2, 13/2, -15/2, -19, -31/2, 2, -2, -4] ∧ jordanCoords 8 ℚ x8 x8 = ![75, 77, 75, 1, -3, -11, -27, 1, 29, -13, -13, 3, -26, -2, 9, 3, -10, 22, 9, 13, -15, 19, -13, 3, 7, 1, 7] := by
  decide +kernel

example : StructAlg.equivFun (hermitianRankThreeJordanProduct 8 ℚ x8 y8) = ![6, 7, -12, 7, -9, 19, -21/2, -3/2, -11/2, -5/2, -32, 11, 2, -5/2, 3/2, -19, -15/2, 5, 9/2, 15/2, -13/2, -19/2, 20, 9, 19, -5, 1/2] := by
  rw [hermitianRankThreeJordanProduct, LinearMap.mul_apply', mul_eq_jordanCoords]
  exact products8.1

example (k : Fin 27) : eval x8 (hermitianRankThreeJordanSquaring 8 ℚ k) =
    (![75, 77, 75, 1, -3, -11, -27, 1, 29, -13, -13, 3, -26, -2, 9, 3, -10, 22, 9, 13, -15, 19, -13, 3, 7, 1, 7] : Fin 27 → ℚ) k := by
  exact (StructAlg.eval_diagonalPolynomial_mul x8 k).trans
    (congrFun ((mul_eq_jordanCoords 8 ℚ x8 x8).trans products8.2.2.2) k)

example : StructAlg.equivFun (hermitianRankThreeJordanAssociator 8 ℚ x8 y8 z8) =
    ![329/2, -109/2, -110, -3/4, -529/4, 129/2, 309/4, -60, -57/2, 63/4, -136, -391/4, 83/4, -223/4, 39, 46, -93/4, 563/4, -139/4, -205/2, -567/4, -1, 323/4, 59/2, 51/4, -31/2, 271/4] := by
  simp only [hermitianRankThreeJordanAssociator, associatorMap_apply, map_sub, mul_eq_jordanCoords]
  change jordanCoords 8 ℚ (jordanCoords 8 ℚ x8 y8) z8 - jordanCoords 8 ℚ x8 (jordanCoords 8 ℚ y8 z8) = _
  rw [products8.1, products8.2.1]
  decide +kernel

example : StructAlg.equivFun (hermitianRankThreeJordanTripleProduct 8 ℚ x8 y8 z8) =
    ![96, -45, 15, -75, -49, 379/2, 14, 235/2, -135, -23, -147, 63/2, -28, -73, 140, -74, -66, 219/2, 161/2, 67, 91/2, 0, 249/2, 129/2, 173/2, -163/2, 40] := by
  simp only [hermitianRankThreeJordanTripleProduct, jordanTripleMap_apply, map_add, map_sub,
    mul_eq_jordanCoords]
  change jordanCoords 8 ℚ (jordanCoords 8 ℚ x8 y8) z8 + jordanCoords 8 ℚ x8 (jordanCoords 8 ℚ y8 z8) -
    jordanCoords 8 ℚ (jordanCoords 8 ℚ x8 z8) y8 = _
  rw [products8.1, products8.2.1, products8.2.2.1]
  decide +kernel

example (k : Fin 27) : eval (Fin.append x8 y8) (hermitianRankThreeJordanQuadraticRepresentation 8 ℚ k) =
    (![-104, -339, -102, 82, 41, -50, 104, -63, -143, 66, 44, 148, -2, -21, -38, -46, 15, 105, 44, -39, 25, -51, 221, -80, -27, 46, -19] : Fin 27 → ℚ) k := by
  refine (StructAlg.eval_quadraticRepresentationPolynomial x8 y8 k).trans (congrFun ?_ k)
  change StructAlg.equivFun ((2 : ℚ) • (x8 * (x8 * y8)) - x8 * x8 * y8) = _
  simp only [map_sub, map_smul, mul_eq_jordanCoords]
  change (2 : ℚ) • jordanCoords 8 ℚ x8 (jordanCoords 8 ℚ x8 y8) - jordanCoords 8 ℚ (jordanCoords 8 ℚ x8 x8) y8 = _
  rw [products8.1, products8.2.2.2]
  decide +kernel

example : inverse 8 ℚ x8 = ![41/55, 37/55, 7/11, 1/55, 2/55, 12/55, 24/55, -4/55, -26/55, 12/55, 1/5, -4/55, 24/55, 1/11, -1/5, -4/55, 8/55, -21/55, -1/5, -3/11, 14/55, -4/11, 3/11, 0, -4/55, 2/55, -8/55] := by
  decide +kernel

/-! The determinant at points, through `det_map`. -/

example : eval (![1, 0, -3, -3, -3, 2] : Fin 6 → ℚ) (hermitianRankThreeJordanDeterminant 1 ℚ 0) =
    59 := by
  rw [hermitianRankThreeJordanDeterminant, det_map]
  simp only [eval_X]
  decide +kernel

example : eval (![0, 0, -3, 1, 2, 2, 0, -1, 3] : Fin 9 → ℚ) (hermitianRankThreeJordanDeterminant 2 ℚ 0) =
    -13 := by
  rw [hermitianRankThreeJordanDeterminant, det_map]
  simp only [eval_X]
  decide +kernel

example : eval (![-3, -2, 3, -3, 1, -1, 2, -2, 1, -2, 2, -1, 1, 3, 3] : Fin 15 → ℚ) (hermitianRankThreeJordanDeterminant 4 ℚ 0) =
    45 := by
  rw [hermitianRankThreeJordanDeterminant, det_map]
  simp only [eval_X]
  decide +kernel

example : eval (![-1, 1, -1, 2, -1, 1, -3, 3, 0, -2, 2, 0, 1, 3, 0, 2, 2, -2, -2, 3, -2, 1, -1, 2, 3, 1, -2] : Fin 27 → ℚ) (hermitianRankThreeJordanDeterminant 8 ℚ 0) =
    98 := by
  rw [hermitianRankThreeJordanDeterminant, det_map]
  simp only [eval_X]
  decide +kernel

/-! The identity `x ∘ x^# = det(x) I` for `m = 4` and `m = 8`. -/

example : jordanCoords 4 ℚ ![-3, 2, 3, 3, 0, -2, -1, 1, -2, 2, 1, -3, 0, -2, 0] (sharp 4 ℚ ![-3, 2, 3, 3, 0, -2, -1, 1, -2, 2, 1, -3, 0, -2, 0]) =
    fun c : Fin 15 => -53 * (if (c : ℕ) < 3 then 1 else 0) := by
  decide +kernel

example : det 4 ℚ ![-3, 2, 3, 3, 0, -2, -1, 1, -2, 2, 1, -3, 0, -2, 0] = -53 := by
  decide +kernel

example : jordanCoords 8 ℚ ![1, -3, -3, -3, 0, -3, 1, -1, 1, -1, 3, 1, -1, -3, -1, -1, 1, -1, 3, 0, 1, -2, -1, -2, -3, 1, 3] (sharp 8 ℚ ![1, -3, -3, -3, 0, -3, 1, -1, 1, -1, 3, 1, -1, -3, -1, -1, 1, -1, 3, 0, 1, -2, -1, -2, -3, 1, 3]) =
    fun c : Fin 27 => -21 * (if (c : ℕ) < 3 then 1 else 0) := by
  decide +kernel

example : det 8 ℚ ![1, -3, -3, -3, 0, -3, 1, -1, 1, -1, 3, 1, -1, -3, -1, -1, 1, -1, 3, 0, 1, -2, -1, -2, -3, 1, 3] = -21 := by
  decide +kernel

end Catalogue.Tests.HermitianJordanAlgebrasRankThree
