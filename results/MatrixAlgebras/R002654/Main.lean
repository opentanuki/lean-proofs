import OpenTanuki.Catalogue.StructuredProducts

/-! Over every field of characteristic zero, a straight-line program for the product of an upper
triangular and a zero-diagonal skew-symmetric 2 × 2 matrix uses at least 3 operations, one for each
of 3 linearly independent outputs. -/

namespace MatrixAlgebras.R002654

open OpenTanuki

/-- Over every field of characteristic zero, every program for the product of an upper triangular
and a zero-diagonal skew-symmetric 2 × 2 matrix uses at least 3 operations. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    3 ≤ StraightLine.totalComplexity
      (Structured.upperTimesSkew F 2).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor F _ _ _ _ _
    ![0, 1, 2]
    ![1, 0, 2]
    ![0, 0, 0]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R002654
