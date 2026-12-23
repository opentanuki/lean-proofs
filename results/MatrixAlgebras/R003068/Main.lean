import OpenTanuki.Catalogue.IntCertificates

/-! Over every field of characteristic zero, a straight-line program for the product of two
zero-diagonal skew-symmetric 4 × 4 matrices uses at least 16 operations: its 16 outputs are linearly
independent, as an integer certificate with factor 2 shows. -/

namespace MatrixAlgebras.R003068

open OpenTanuki

/-- Over every field of characteristic zero, every program for the product of two zero-diagonal
skew-symmetric 4 × 4 matrices uses at least 16 operations. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    16 ≤ StraightLine.totalComplexity
      (Structured.skewTimesSkew F 4).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor_of_certificate F _ _ _ _ _
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
    ![0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 3, 1, 4, 2, 2, 2]
    ![0, 3, 3, 4, 1, 1, 1, 2, 0, 0, 3, 2, 0, 0, 1, 2]
    (by decide +kernel)
    (Matrix.of ![![-1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1],
      ![0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2]])
    2 (by norm_num) (by decide +kernel)

end MatrixAlgebras.R003068
