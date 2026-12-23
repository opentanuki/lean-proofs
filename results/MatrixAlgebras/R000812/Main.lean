import OpenTanuki.Catalogue.BilinearCounts

/-! Over every field of characteristic zero, a straight-line program for the product of a 2 × 2
matrix and a 2 × 10 matrix uses at least 20 operations, one for each of its linearly independent
outputs. -/

namespace MatrixAlgebras.R000812

open OpenTanuki

/-- Over every field of characteristic zero, every program for `⟨2, 2, 10⟩` uses at least 20
operations. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    20 ≤ StraightLine.totalComplexity
      (Tensor.matMul 2 2 10 : Tensor _ _ _ F).bilinearPolynomial :=
  le_trans (by norm_num) (Tensor.le_totalComplexity_matMul F 2 2 10 (by norm_num))

end MatrixAlgebras.R000812
