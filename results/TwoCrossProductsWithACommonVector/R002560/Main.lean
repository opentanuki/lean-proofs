import Catalogue.Maps.TwoCrossProductsWithACommonVector
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.KoszulCertificate

/-! In characteristic three, the pair of cross products `(u × v, u × w)` has border rank at least
nine: the degree-one Koszul flattening of its coordinate tensor along the common vector is an
`18 × 18` matrix of determinant `4`, which is nonzero in characteristic three. -/

namespace TwoCrossProductsWithACommonVector.R002560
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
    9 ≤ OpenTanuki.bilinearBorderRank (Catalogue.twoCrossProductsWithACommonVector R) := by
  rw [bilinearBorderRank_eq (Pi.basisFun R (Fin 3)) (Pi.basisFun R (Fin 6)) (Pi.basisFun R (Fin 6)),
    tensor_eq]
  have h := le_borderRank_of_int_koszul R T (fun i x => if i = x then 1 else 0)
    ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4),
      (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5)]
    ![((0, 1), 0), ((0, 1), 1), ((0, 1), 2), ((0, 1), 3), ((0, 1), 4), ((0, 1), 5), ((0, 2), 0),
      ((0, 2), 1), ((0, 2), 2), ((0, 2), 3), ((0, 2), 4), ((0, 2), 5), ((1, 2), 0), ((1, 2), 1),
      ((1, 2), 2), ((1, 2), 3), ((1, 2), 4), ((1, 2), 5)]
    ![![0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1],
      ![0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0],
      ![0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0],
      ![1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0]] 2 (by decide)
    (by rw [Ne, CharP.intCast_eq_zero_iff R 3]; decide)
  omega

end TwoCrossProductsWithACommonVector.R002560