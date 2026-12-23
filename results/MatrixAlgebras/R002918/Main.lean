import OpenTanuki.Catalogue.StructuredProducts

/-! Over every field of characteristic zero, a straight-line program for the product of a symmetric
and a diagonal-plus-skew 4 × 4 matrix uses at least 16 operations, one for each of 16 linearly
independent outputs. -/

namespace MatrixAlgebras.R002918

open OpenTanuki

/-- Over every field of characteristic zero, every program for the product of a symmetric and a
diagonal-plus-skew 4 × 4 matrix uses at least 16 operations. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    16 ≤ StraightLine.totalComplexity
      (Structured.symmetricTimesDiagSkew F 4).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor F _ _ _ _ _
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
    ![0, 0, 0, 0, 1, 4, 1, 1, 2, 2, 7, 2, 3, 3, 3, 9]
    ![0, 1, 2, 3, 0, 4, 2, 3, 0, 1, 7, 3, 0, 1, 2, 9]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R002918
