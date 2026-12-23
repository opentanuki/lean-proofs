import OpenTanuki.Catalogue.StructuredProducts

/-! Over every field of characteristic zero, a straight-line program for the product of an upper
triangular and a zero-diagonal skew-symmetric 4 × 4 matrix uses at least 15 operations, one for each
of 15 linearly independent outputs. -/

namespace MatrixAlgebras.R003032

open OpenTanuki

/-- Over every field of characteristic zero, every program for the product of an upper triangular
and a zero-diagonal skew-symmetric 4 × 4 matrix uses at least 15 operations. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    15 ≤ StraightLine.totalComplexity
      (Structured.upperTimesSkew F 4).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor F _ _ _ _ _
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
    ![1, 0, 0, 0, 4, 5, 4, 4, 7, 7, 8, 7, 9, 9, 9]
    ![0, 0, 1, 2, 0, 3, 3, 4, 1, 3, 5, 5, 2, 4, 5]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R003032
