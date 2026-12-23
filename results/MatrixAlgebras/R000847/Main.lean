import OpenTanuki.Catalogue.BilinearCounts

/-! Over every field of characteristic zero, a quadratic algorithm for the product of a 2 × 2 matrix
and a 2 × 14 matrix uses at least 28 products of linear forms, one for each of its linearly
independent outputs. -/

namespace MatrixAlgebras.R000847

open OpenTanuki

/-- Over every field of characteristic zero, every program for `⟨2, 2, 14⟩` uses at least 28
products. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    28 ≤ StraightLine.multiplicativeComplexity
      (Tensor.matMul 2 2 14 : Tensor _ _ _ F).bilinearPolynomial :=
  le_trans (by norm_num) (Tensor.le_multiplicativeComplexity_matMul F 2 2 14 (by norm_num))

end MatrixAlgebras.R000847
