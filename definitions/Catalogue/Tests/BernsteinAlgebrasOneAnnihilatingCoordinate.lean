import Catalogue.BernsteinAlgebrasOneAnnihilatingCoordinate

/-! Checks of the definitions of the Bernstein algebras `B(m, β)` against the records O000255,
M000505, M000779, M000780, and M000956, for `m = 2` and `β := ((1, -2), (-2, 3))` over `ℚ`, with
the basis `e, u_1, u_2, z`. The expected values were computed outside Lean from the records'
formulas: the products `e e = e`, `e u = u e = u / 2`, `u v = β(u, v) z`, and `z a = a z = 0`, the
square `a^2 e + a u + β(u, u) z` of `x = a e + u + c z`, the associator `(xy)w - x(yw)`, and the
weight `a`, at `x := (3, 1, -2, 5)`, `y := (1, 2, 1, -1)`, and `w := (-1, 1, 3, 2)`; and the
multiplication table and two products for a form that is not symmetric. -/

namespace Catalogue.Tests.BernsteinAlgebrasOneAnnihilatingCoordinate

open Catalogue OpenTanuki MvPolynomial Module

/-- `2` is invertible in `ℚ`. -/
instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

/-- The form of the checks. -/
def β : Matrix (Fin 2) (Fin 2) ℚ := !![1, -2; -2, 3]

/-- The element `x`. -/
def x : BernsteinAlgebrasOneAnnihilatingCoordinate 2 ℚ β := ![3, 1, -2, 5]

/-- The element `y`. -/
def y : BernsteinAlgebrasOneAnnihilatingCoordinate 2 ℚ β := ![1, 2, 1, -1]

/-- The element `w`. -/
def w : BernsteinAlgebrasOneAnnihilatingCoordinate 2 ℚ β := ![-1, 1, 3, 2]

/-! The structure constants: `T a b c` is the coefficient of the `c`-th basis element in the
product of the `a`-th and the `b`-th. -/

example : ∀ a b c : Fin 4, BernsteinAlgebrasOneAnnihilatingCoordinate.tensor 2 ℚ β a b c =
    (![![![1, 0, 0, 0], ![0, 1/2, 0, 0], ![0, 0, 1/2, 0], ![0, 0, 0, 0]],
      ![![0, 1/2, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, -2], ![0, 0, 0, 0]],
      ![![0, 0, 1/2, 0], ![0, 0, 0, -2], ![0, 0, 0, 3], ![0, 0, 0, 0]],
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]] :
      Fin 4 → Fin 4 → Fin 4 → ℚ) a b c := by
  decide +kernel

/-! The product, the square `(9, 3, -6, 21)`, the associator, and the weight. -/

example : StructAlg.equivFun (bernsteinAlgebraMultiplication 2 ℚ β x y) = ![3, 7/2, 1/2, 2] := by
  decide +kernel

example (k : Fin 4) : eval x (bernsteinAlgebraSquaring 2 ℚ β k) =
    (![9, 3, -6, 21] : Fin 4 → ℚ) k := by
  refine (StructAlg.eval_diagonalPolynomial_mul x k).trans (congrFun ?_ k)
  decide +kernel

example : StructAlg.equivFun (bernsteinAlgebraAssociator 2 ℚ β x y w) = ![0, 1, 7/4, -7/2] := by
  decide +kernel

example : bernsteinAlgebraWeight 2 ℚ β x = ![3] := by
  decide +kernel

/-! A form that is not symmetric, `β' := ((1, -2), (3, 1/2))`, used as given: `u_1 u_2 = -2 z` and
`u_2 u_1 = 3 z`, so that `xy ≠ yx`. -/

/-- The nonsymmetric form of the checks. -/
def β' : Matrix (Fin 2) (Fin 2) ℚ := !![1, -2; 3, 1/2]

example : ∀ a b c : Fin 4, BernsteinAlgebrasOneAnnihilatingCoordinate.tensor 2 ℚ β' a b c =
    (![![![1, 0, 0, 0], ![0, 1/2, 0, 0], ![0, 0, 1/2, 0], ![0, 0, 0, 0]],
      ![![0, 1/2, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, -2], ![0, 0, 0, 0]],
      ![![0, 0, 1/2, 0], ![0, 0, 0, 3], ![0, 0, 0, 1/2], ![0, 0, 0, 0]],
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]] :
      Fin 4 → Fin 4 → Fin 4 → ℚ) a b c := by
  decide +kernel

example : StructAlg.equivFun (bernsteinAlgebraMultiplication 2 ℚ β' ![3, 1, -2, 5] ![1, 2, 1, -1]) =
    ![3, 7/2, 1/2, -13] ∧
    StructAlg.equivFun (bernsteinAlgebraMultiplication 2 ℚ β' ![1, 2, 1, -1] ![3, 1, -2, 5]) =
    ![3, 7/2, 1/2, 12] := by
  decide +kernel

end Catalogue.Tests.BernsteinAlgebrasOneAnnihilatingCoordinate
