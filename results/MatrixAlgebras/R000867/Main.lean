import OpenTanuki.Catalogue.BilinearCounts
import OpenTanuki.Standard.TwoByTwo

/-! Over every field of characteristic zero, a straight-line program for the product of a 2 × 2
matrix and a 2 × 3 matrix uses at least 6 operations, half of the tensor rank bound 11 rounded up.
-/

namespace MatrixAlgebras.R000867

open OpenTanuki

/-- Over every field of characteristic zero, every program for `⟨2, 2, 3⟩` uses at least 6
operations. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    6 ≤ StraightLine.totalComplexity
      (Tensor.matMul 2 2 3 : Tensor _ _ _ F).bilinearPolynomial :=
  le_trans (by norm_num) (Tensor.le_totalComplexity_of_le_tensorRank _ (tensorRank_matMul_two_two (F := F) 3).ge)

end MatrixAlgebras.R000867
