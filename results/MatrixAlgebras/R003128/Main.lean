import OpenTanuki.Catalogue.StructuredProducts

/-! Over every field of characteristic zero, a straight-line program for the product of a symmetric
and a diagonal-plus-skew 5 × 5 matrix uses at least 25 operations, one for each of 25 linearly
independent outputs. -/

namespace MatrixAlgebras.R003128

open OpenTanuki

/-- Over every field of characteristic zero, every program for the product of a symmetric and a
diagonal-plus-skew 5 × 5 matrix uses at least 25 operations. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    25 ≤ StraightLine.totalComplexity
      (Structured.symmetricTimesDiagSkew F 5).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor F _ _ _ _ _
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
    ![0, 0, 0, 0, 0, 1, 5, 1, 1, 1, 2, 2, 9, 2, 2, 3, 3, 3, 12, 3, 4, 4, 4, 4, 14]
    ![0, 1, 2, 3, 4, 0, 5, 2, 3, 4, 0, 1, 9, 3, 4, 0, 1, 2, 12, 4, 0, 1, 2, 3, 14]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R003128
