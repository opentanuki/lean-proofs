import Catalogue.Maps.TwoCrossProductsWithACommonVector
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.SignedPattern

namespace TwoCrossProductsWithACommonVector.R002563
open OpenTanuki Catalogue

/-- The sign pattern of two cross products with a common vector `u`: output `k` of `u ⨯₃ v` and
output `k + 3` of `u ⨯₃ w`. -/
def tcpSigns (i : Fin 3) (j : Fin 6) (o : Fin 6) : Option Bool :=
  if (i, j, o) ∈ ([(1, 2, 0), (2, 0, 1), (0, 1, 2), (1, 5, 3), (2, 3, 4), (0, 4, 5)] :
      List (Fin 3 × Fin 6 × Fin 6)) then some false
  else if (i, j, o) ∈ ([(2, 1, 0), (0, 2, 1), (1, 0, 2), (2, 4, 3), (0, 5, 4), (1, 3, 5)] :
      List (Fin 3 × Fin 6 × Fin 6)) then some true
  else none

theorem tcp_eval (R : Type) [CommRing R] (x : Fin 3 → R) (y : Fin 6 → R) :
    Catalogue.twoCrossProductsWithACommonVector R x y =
      (Tensor.ofSigns tcpSigns : Tensor 3 6 6 R).eval x y := by
  funext o
  fin_cases o <;>
    simp [Catalogue.twoCrossProductsWithACommonVector, Tensor.eval, Fin.sum_univ_succ,
      Tensor.ofSigns, tcpSigns, cross_apply] <;> ring

theorem tcp_le (R : Type) [CommRing R] :
    StraightLine.totalComplexity
      (coordinatePolynomials (Catalogue.twoCrossProductsWithACommonVector R)) ≤ 18 := by
  rw [coordinatePolynomials_of_eval _ _ (tcp_eval R)]
  exact totalComplexity_ofSigns_le _ (by decide) _ (by decide)

theorem main (R : Type) [Field R] (hchar2 : (2 : R) ≠ 0) :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomials (Catalogue.twoCrossProductsWithACommonVector R)) ≤ 18 := by
  have _h := hchar2
  exact tcp_le R

end TwoCrossProductsWithACommonVector.R002563