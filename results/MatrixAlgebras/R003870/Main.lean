import OpenTanuki.Catalogue.BilinearCounts
import MatrixAlgebras.R003867.Main

/-! Over every field, a straight-line program for the product of two 12 × 12 matrices uses at least
162 operations, half of the tensor rank bound 324 rounded up. -/

namespace MatrixAlgebras.R003870

open OpenTanuki

/-- Over every field, every program for `⟨12, 12, 12⟩` uses at least 162 operations. -/
theorem main (F : Type*) [Field F] :
    162 ≤ StraightLine.totalComplexity
      (Tensor.matMul 12 12 12 : Tensor _ _ _ F).bilinearPolynomial :=
  le_trans (by norm_num) (Tensor.le_totalComplexity_of_le_tensorRank _ (MatrixAlgebras.R003867.main F))

end MatrixAlgebras.R003870
