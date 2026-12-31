import Catalogue.Quaternions
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Catalogue.SignedPattern
import Mathlib.Basic.Real.Basic

/-! Each coordinate of the cross product of two pure quaternions is a difference of two products
of one coordinate of each factor, so three products of pairs and three subtractions after six
products compute it: nine operations. -/

namespace Quaternions.R010476
open OpenTanuki Catalogue

/-- The sign pattern of the cross product: `(x × y)_0 = x_1 y_2 - x_2 y_1` and cyclically. -/
def crossSigns (i j o : Fin 3) : Option Bool :=
  if (i, j, o) ∈ ([(1, 2, 0), (2, 0, 1), (0, 1, 2)] : List (Fin 3 × Fin 3 × Fin 3)) then some false
  else if (i, j, o) ∈ ([(2, 1, 0), (0, 2, 1), (1, 0, 2)] : List (Fin 3 × Fin 3 × Fin 3)) then
    some true
  else none

theorem cross_eval (R : Type) [CommRing R] (x y : Fin 3 → R) :
    pureQuaternionCrossProduct R x y = (Tensor.ofSigns crossSigns : Tensor 3 3 3 R).eval x y := by
  funext o
  fin_cases o <;>
    simp [pureQuaternionCrossProduct, Quaternions.ofPure, Quaternions.imPart, Tensor.eval,
      Fin.sum_univ_succ, Tensor.ofSigns, crossSigns, sub_eq_add_neg]

theorem main  :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomials (Catalogue.pureQuaternionCrossProduct ℝ)) ≤ 9 := by
  rw [coordinatePolynomials_of_eval _ _ (cross_eval ℝ)]
  exact totalComplexity_ofSigns_le _ (by decide) _ (by decide)

end Quaternions.R010476