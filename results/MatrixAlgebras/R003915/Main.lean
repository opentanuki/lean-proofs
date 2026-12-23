import OpenTanuki.Catalogue.BilinearCounts
import MatrixAlgebras.R003912.Main

/-! Over every field, a straight-line program for the product of two 15 × 15 matrices uses at least
259 operations, half of the tensor rank bound 518 rounded up. -/

namespace MatrixAlgebras.R003915

open OpenTanuki

/-- Over every field, every program for `⟨15, 15, 15⟩` uses at least 259 operations. -/
theorem main (F : Type*) [Field F] :
    259 ≤ StraightLine.totalComplexity
      (Tensor.matMul 15 15 15 : Tensor _ _ _ F).bilinearPolynomial :=
  le_trans (by norm_num) (Tensor.le_totalComplexity_of_le_tensorRank _ (MatrixAlgebras.R003912.main F))

end MatrixAlgebras.R003915
