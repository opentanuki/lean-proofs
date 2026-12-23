import OpenTanuki.Catalogue.StructuredProducts

/-! Over every field of characteristic zero, a straight-line program for the product of an upper
triangular and a zero-diagonal skew-symmetric 3 × 3 matrix uses at least 8 operations, one for each
of 8 linearly independent outputs. -/

namespace MatrixAlgebras.R002836

open OpenTanuki

/-- Over every field of characteristic zero, every program for the product of an upper triangular
and a zero-diagonal skew-symmetric 3 × 3 matrix uses at least 8 operations. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    8 ≤ StraightLine.totalComplexity
      (Structured.upperTimesSkew F 3).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor F _ _ _ _ _
    ![0, 1, 2, 3, 4, 5, 6, 7]
    ![1, 0, 0, 3, 4, 3, 5, 5]
    ![0, 0, 1, 0, 2, 2, 1, 2]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R002836
