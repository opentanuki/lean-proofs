import OpenTanuki.Catalogue.BilinearCounts

/-! Over every field of characteristic zero, a quadratic algorithm for the product of a 2 × 2 matrix
and a 2 × 5 matrix uses at least 10 products of linear forms, one for each of its linearly
independent outputs. -/

namespace MatrixAlgebras.R000914

open OpenTanuki

/-- Over every field of characteristic zero, every program for `⟨2, 2, 5⟩` uses at least 10
products. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    10 ≤ StraightLine.multiplicativeComplexity
      (Tensor.matMul 2 2 5 : Tensor _ _ _ F).bilinearPolynomial :=
  le_trans (by norm_num) (Tensor.le_multiplicativeComplexity_matMul F 2 2 5 (by norm_num))

end MatrixAlgebras.R000914
