import OpenTanuki.Catalogue.BilinearCounts
import MatrixAlgebras.R003926.Main

/-! Over every field, a straight-line program for the product of two 16 × 16 matrices uses at least
296 operations, half of the tensor rank bound 592 rounded up. -/

namespace MatrixAlgebras.R003929

open OpenTanuki

/-- Over every field, every program for `⟨16, 16, 16⟩` uses at least 296 operations. -/
theorem main (F : Type*) [Field F] :
    296 ≤ StraightLine.totalComplexity
      (Tensor.matMul 16 16 16 : Tensor _ _ _ F).bilinearPolynomial :=
  le_trans (by norm_num) (Tensor.le_totalComplexity_of_le_tensorRank _ (MatrixAlgebras.R003926.main F))

end MatrixAlgebras.R003929
