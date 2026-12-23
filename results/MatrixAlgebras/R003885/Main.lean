import OpenTanuki.Catalogue.BilinearCounts
import MatrixAlgebras.R003882.Main

/-! Over every field, a straight-line program for the product of two 13 × 13 matrices uses at least
192 operations, half of the tensor rank bound 384 rounded up. -/

namespace MatrixAlgebras.R003885

open OpenTanuki

/-- Over every field, every program for `⟨13, 13, 13⟩` uses at least 192 operations. -/
theorem main (F : Type*) [Field F] :
    192 ≤ StraightLine.totalComplexity
      (Tensor.matMul 13 13 13 : Tensor _ _ _ F).bilinearPolynomial :=
  le_trans (by norm_num) (Tensor.le_totalComplexity_of_le_tensorRank _ (MatrixAlgebras.R003882.main F))

end MatrixAlgebras.R003885
