import OpenTanuki.Catalogue.StructuredProducts

/-! Over every field of characteristic zero, a straight-line program for the product of an upper
triangular and a diagonal-plus-skew 3 × 3 matrix uses at least 9 operations, one for each of 9
linearly independent outputs. -/

namespace MatrixAlgebras.R002794

open OpenTanuki

/-- Over every field of characteristic zero, every program for the product of an upper triangular
and a diagonal-plus-skew 3 × 3 matrix uses at least 9 operations. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    9 ≤ StraightLine.totalComplexity
      (Structured.upperTimesDiagSkew F 3).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor F _ _ _ _ _
    ![0, 1, 2, 3, 4, 5, 6, 7, 8]
    ![0, 0, 0, 3, 3, 3, 5, 5, 5]
    ![0, 1, 2, 1, 3, 4, 2, 4, 5]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R002794
