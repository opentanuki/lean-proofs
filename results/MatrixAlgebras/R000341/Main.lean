import Catalogue.Maps.MatrixMultiplicationOneLayerBoundary
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.OneLayerBoundary
import Catalogue.RankHelpers.NonassociativeBounds

/-! The one-layer boundary of `⟨2, 2, 4⟩` with corner coefficient `0` keeps the 12
terms `x_ij y_jk` with at least one last index other than the corner, one product each, so its
border rank is at most its tensor rank, at most 12. -/

namespace MatrixAlgebras.R000341
open OpenTanuki Catalogue

theorem main (R : Type) [Field R] :
    OpenTanuki.bilinearBorderRank (Catalogue.matrixMultiplicationOneLayerBoundary R 1 1 3 (0 : R)) ≤ 12 := by
  rw [bilinearBorderRank_of_eval _ _ fun _ _ => rfl]
  refine (borderRank_le_tensorRank _).trans ?_
  refine (Phase1.tensorRank_le_card_int_support _ (Tensor.oneLayerBoundary ℤ 1 1 3 0)
    fun x y z h => ?_).trans_eq (by decide +kernel)
  rw [Tensor.oneLayerBoundary_eq_cast R 1 1 3 (lamZ := 0) (by simp), h, Int.cast_zero]

end MatrixAlgebras.R000341