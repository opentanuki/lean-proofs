import Catalogue.Maps.TwoCrossProductsWithACommonVector
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.IntegerCertificate

/-! The pair of cross products `(u × v, u × w)` has border rank at most ten over every field:
five products compute each cross product, and border rank is at most tensor rank. -/

namespace TwoCrossProductsWithACommonVector.R002561
open OpenTanuki Catalogue

/-- The coordinate tensor of `(u, (v, w)) ↦ (u × v, u × w)`. -/
def T : Tensor 3 6 6 ℤ :=
  ![![![0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, -1, 0]],
    ![![0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1],
      ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0]],
    ![![0, 1, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0],
      ![0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0]]]

theorem tensor_eq (R : Type) [Field R] :
    bilinearTensor (Pi.basisFun R (Fin 3)) (Pi.basisFun R (Fin 6)) (Pi.basisFun R (Fin 6))
      (twoCrossProductsWithACommonVector R) = fun i j o => (T i j o : R) := by
  funext i j o
  simp only [bilinearTensor, Pi.basisFun_apply, Pi.basisFun_repr]
  fin_cases i <;> fin_cases j <;> fin_cases o <;>
    simp [twoCrossProductsWithACommonVector, T, cross_apply]

theorem main (R : Type) [Field R] [CharP R 3] :
    OpenTanuki.bilinearBorderRank (Catalogue.twoCrossProductsWithACommonVector R) ≤ 10 := by
  rw [bilinearBorderRank_eq (Pi.basisFun R (Fin 3)) (Pi.basisFun R (Fin 6)) (Pi.basisFun R (Fin 6)),
    tensor_eq]
  refine (borderRank_le_tensorRank _).trans ?_
  exact tensorRank_le_of_int R T
    ![![1, 0, 0],
      ![0, 1, 0],
      ![1, 0, 1],
      ![1, 1, 1],
      ![0, 0, 1],
      ![1, 0, 0],
      ![0, 1, 0],
      ![1, 0, 1],
      ![1, 1, 1],
      ![0, 0, 1]]
    ![![0, 1, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0],
      ![0, 1, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0],
      ![1, 1, 1, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 1, 1],
      ![0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 1, 1, 1]]
    ![![1, 1, 1, 0, 0, 0],
      ![0, 0, -1, 0, 0, 0],
      ![-1, -1, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 1, 1, 1],
      ![0, 0, 0, 0, 0, -1],
      ![0, 0, 0, -1, -1, 0],
      ![0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 1, 0]]
    (by decide)

end TwoCrossProductsWithACommonVector.R002561