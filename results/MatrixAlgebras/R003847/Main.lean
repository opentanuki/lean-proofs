import OpenTanuki.Catalogue.BilinearCounts
import MatrixAlgebras.R003838.Main

/-! Over every field, a straight-line program for the product of two 10 × 10 matrices uses at least
110 operations, half of the tensor rank bound 220 rounded up. -/

namespace MatrixAlgebras.R003847

open OpenTanuki

/-- Over every field, every program for `⟨10, 10, 10⟩` uses at least 110 operations. -/
theorem main (F : Type*) [Field F] :
    110 ≤ StraightLine.totalComplexity
      (Tensor.matMul 10 10 10 : Tensor _ _ _ F).bilinearPolynomial :=
  le_trans (by norm_num) (Tensor.le_totalComplexity_of_le_tensorRank _ (MatrixAlgebras.R003838.main F))

end MatrixAlgebras.R003847
