import OpenTanuki.Catalogue.StructuredProducts

/-! Over every field of characteristic zero, a straight-line program for the product of a
zero-diagonal skew-symmetric 3 × 3 matrix and a dense 3 × 3 matrix uses at least 9 operations, one
for each of 9 linearly independent outputs. -/

namespace MatrixAlgebras.R002852

open OpenTanuki

/-- Over every field of characteristic zero, every program for the product of a zero-diagonal
skew-symmetric 3 × 3 matrix and a dense 3 × 3 matrix uses at least 9 operations. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    9 ≤ StraightLine.totalComplexity
      (Structured.skewTimesDense F 3 3).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor F _ _ _ _ _
    ![0, 1, 2, 3, 4, 5, 6, 7, 8]
    ![0, 0, 0, 0, 0, 0, 1, 1, 1]
    ![3, 4, 5, 0, 1, 2, 0, 1, 2]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R002852
