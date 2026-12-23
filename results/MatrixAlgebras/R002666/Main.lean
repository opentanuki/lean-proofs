import OpenTanuki.Catalogue.StructuredProducts

/-! Over every field of characteristic zero, a straight-line program for the product of a
zero-diagonal skew-symmetric 2 × 2 matrix and a dense 2 × 2 matrix uses at least 4 operations, one
for each of 4 linearly independent outputs. -/

namespace MatrixAlgebras.R002666

open OpenTanuki

/-- Over every field of characteristic zero, every program for the product of a zero-diagonal
skew-symmetric 2 × 2 matrix and a dense 2 × 2 matrix uses at least 4 operations. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    4 ≤ StraightLine.totalComplexity
      (Structured.skewTimesDense F 2 2).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor F _ _ _ _ _
    ![0, 1, 2, 3]
    ![0, 0, 0, 0]
    ![2, 3, 0, 1]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R002666
