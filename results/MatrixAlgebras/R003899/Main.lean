import OpenTanuki.Catalogue.BilinearCounts
import MatrixAlgebras.R003896.Main

/-! Over every field, a straight-line program for the product of two 14 × 14 matrices uses at least
224 operations, half of the tensor rank bound 448 rounded up. -/

namespace MatrixAlgebras.R003899

open OpenTanuki

/-- Over every field, every program for `⟨14, 14, 14⟩` uses at least 224 operations. -/
theorem main (F : Type*) [Field F] :
    224 ≤ StraightLine.totalComplexity
      (Tensor.matMul 14 14 14 : Tensor _ _ _ F).bilinearPolynomial :=
  le_trans (by norm_num) (Tensor.le_totalComplexity_of_le_tensorRank _ (MatrixAlgebras.R003896.main F))

end MatrixAlgebras.R003899
