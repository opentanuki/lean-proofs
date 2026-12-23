import OpenTanuki.Catalogue.BilinearCounts
import OpenTanuki.Standard.TwoByTwo

/-! Over every field, a straight-line program for the product of two 2 × 2 matrices uses at least 4
operations, half of the tensor rank bound 7 rounded up. -/

namespace MatrixAlgebras.R003943

open OpenTanuki

/-- Over every field, every program for `⟨2, 2, 2⟩` uses at least 4 operations. -/
theorem main (F : Type*) [Field F] :
    4 ≤ StraightLine.totalComplexity
      (Tensor.matMul 2 2 2 : Tensor _ _ _ F).bilinearPolynomial :=
  le_trans (by norm_num) (Tensor.le_totalComplexity_of_le_tensorRank _ (tensorRank_matMul_two_two (F := F) 2).ge)

end MatrixAlgebras.R003943
