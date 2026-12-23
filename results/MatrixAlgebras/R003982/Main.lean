import OpenTanuki.Standard.BlaeserRectangular
import OpenTanuki.Catalogue.BilinearCounts

/-! Over every field, a straight-line program for the product of two 7 × 7 matrices uses at least 52
operations, half of the tensor rank bound 103 rounded up. -/

namespace MatrixAlgebras.R003982

open OpenTanuki

/-- Over every field, every program for `⟨7, 7, 7⟩` uses at least 52 operations. -/
theorem main (F : Type*) [Field F] :
    52 ≤ StraightLine.totalComplexity
      (Tensor.matMul 7 7 7 : Tensor _ _ _ F).bilinearPolynomial :=
  le_trans (by norm_num) (Tensor.le_totalComplexity_of_le_tensorRank _
    (tensorRank_matMul_blaeser_rectangular F 7 7 (by norm_num) le_rfl))

end MatrixAlgebras.R003982
