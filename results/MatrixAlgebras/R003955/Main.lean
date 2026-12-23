import OpenTanuki.Standard.BlaeserRectangular
import OpenTanuki.Catalogue.BilinearCounts

/-! Over every field, a straight-line program for the product of two 5 × 5 matrices uses at least 27
operations, half of the tensor rank bound 53 rounded up. -/

namespace MatrixAlgebras.R003955

open OpenTanuki

/-- Over every field, every program for `⟨5, 5, 5⟩` uses at least 27 operations. -/
theorem main (F : Type*) [Field F] :
    27 ≤ StraightLine.totalComplexity
      (Tensor.matMul 5 5 5 : Tensor _ _ _ F).bilinearPolynomial :=
  le_trans (by norm_num) (Tensor.le_totalComplexity_of_le_tensorRank _
    (tensorRank_matMul_blaeser_rectangular F 5 5 (by norm_num) le_rfl))

end MatrixAlgebras.R003955
