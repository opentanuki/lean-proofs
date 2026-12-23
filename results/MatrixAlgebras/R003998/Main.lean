import OpenTanuki.Catalogue.BilinearCounts
import MatrixAlgebras.R003994.Main

/-! Over every field, a straight-line program for the product of two 8 × 8 matrices uses at least 68
operations, half of the tensor rank bound 136 rounded up. -/

namespace MatrixAlgebras.R003998

open OpenTanuki

/-- Over every field, every program for `⟨8, 8, 8⟩` uses at least 68 operations. -/
theorem main (F : Type*) [Field F] :
    68 ≤ StraightLine.totalComplexity
      (Tensor.matMul 8 8 8 : Tensor _ _ _ F).bilinearPolynomial :=
  le_trans (by norm_num) (Tensor.le_totalComplexity_of_le_tensorRank _ (MatrixAlgebras.R003994.main F))

end MatrixAlgebras.R003998
