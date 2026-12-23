import OpenTanuki.Catalogue.BilinearCounts
import MatrixAlgebras.R002039.Main

/-! Over every field of characteristic zero, a quadratic algorithm for the product of a 3 × 3 matrix
and a 3 × 4 matrix uses at least 12 products of linear forms, half of the tensor rank bound 24. -/

namespace MatrixAlgebras.R002046

open OpenTanuki

/-- Over every field of characteristic zero, every program for `⟨3, 3, 4⟩` uses at least 12
products. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    12 ≤ StraightLine.multiplicativeComplexity
      (Tensor.matMul 3 3 4 : Tensor _ _ _ F).bilinearPolynomial :=
  le_trans (by norm_num) (Tensor.le_multiplicativeComplexity_of_le_tensorRank _ (MatrixAlgebras.R002039.main F))

end MatrixAlgebras.R002046
