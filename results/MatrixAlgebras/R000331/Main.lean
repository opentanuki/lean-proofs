import Catalogue.Maps.MatrixMultiplicationOneLayerBoundary
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.OneLayerBoundary
import Catalogue.RankHelpers.NonassociativeBounds

/-! The one-layer boundary of `⟨2, 2, 3⟩` with corner coefficient `0` keeps the 9
terms `x_ij y_jk` with at least one last index other than the corner, one product each, so its
border rank is at most its tensor rank, at most 9. -/

namespace MatrixAlgebras.R000331
open OpenTanuki Catalogue

theorem main (R : Type) [Field R] :
    OpenTanuki.bilinearBorderRank (Catalogue.matrixMultiplicationOneLayerBoundary R 1 1 2 (0 : R)) ≤ 9 := by
  rw [bilinearBorderRank_of_eval _ _ fun _ _ => rfl]
  refine (borderRank_le_tensorRank _).trans ?_
  refine (Phase1.tensorRank_le_card_int_support _ (Tensor.oneLayerBoundary ℤ 1 1 2 0)
    fun x y z h => ?_).trans_eq (by decide +kernel)
  rw [Tensor.oneLayerBoundary_eq_cast R 1 1 2 (lamZ := 0) (by simp), h, Int.cast_zero]

end MatrixAlgebras.R000331