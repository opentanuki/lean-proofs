import OpenTanuki.Catalogue.BilinearCounts
import MatrixAlgebras.R003853.Main

/-! Over every field, a straight-line program for the product of two 11 × 11 matrices uses at least
135 operations, half of the tensor rank bound 270 rounded up. -/

namespace MatrixAlgebras.R003856

open OpenTanuki

/-- Over every field, every program for `⟨11, 11, 11⟩` uses at least 135 operations. -/
theorem main (F : Type*) [Field F] :
    135 ≤ StraightLine.totalComplexity
      (Tensor.matMul 11 11 11 : Tensor _ _ _ F).bilinearPolynomial :=
  le_trans (by norm_num) (Tensor.le_totalComplexity_of_le_tensorRank _ (MatrixAlgebras.R003853.main F))

end MatrixAlgebras.R003856
