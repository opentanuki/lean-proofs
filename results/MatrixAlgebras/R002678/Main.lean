import OpenTanuki.Catalogue.StructuredProducts

/-! Over every field of characteristic zero, a straight-line program for the product of two
zero-diagonal skew-symmetric 2 × 2 matrices uses at least 1 operations, one for each of 1 linearly
independent outputs. -/

namespace MatrixAlgebras.R002678

open OpenTanuki

/-- Over every field of characteristic zero, every program for the product of two zero-diagonal
skew-symmetric 2 × 2 matrices uses at least 1 operations. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    1 ≤ StraightLine.totalComplexity
      (Structured.skewTimesSkew F 2).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor F _ _ _ _ _
    ![0]
    ![0]
    ![0]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R002678
