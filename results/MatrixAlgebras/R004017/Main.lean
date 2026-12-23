import OpenTanuki.Catalogue.BilinearCounts
import MatrixAlgebras.R004013.Main

/-! Over every field, a straight-line program for the product of two 9 × 9 matrices uses at least 88
operations, half of the tensor rank bound 176 rounded up. -/

namespace MatrixAlgebras.R004017

open OpenTanuki

/-- Over every field, every program for `⟨9, 9, 9⟩` uses at least 88 operations. -/
theorem main (F : Type*) [Field F] :
    88 ≤ StraightLine.totalComplexity
      (Tensor.matMul 9 9 9 : Tensor _ _ _ F).bilinearPolynomial :=
  le_trans (by norm_num) (Tensor.le_totalComplexity_of_le_tensorRank _ (MatrixAlgebras.R004013.main F))

end MatrixAlgebras.R004017
