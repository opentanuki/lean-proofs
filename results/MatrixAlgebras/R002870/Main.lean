import OpenTanuki.Catalogue.IntCertificates
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, a straight-line program for the product of two zero-diagonal
skew-symmetric 3 × 3 matrices uses at least 9 operations: its 9 outputs are linearly independent, as
an integer certificate with factor 2 shows. -/

namespace MatrixAlgebras.R002870

open OpenTanuki

/-- Over the field with three elements, every program for the product of two zero-diagonal
skew-symmetric 3 × 3 matrices uses at least 9 operations. -/
theorem main :
    9 ≤ StraightLine.totalComplexity
      (Structured.skewTimesSkew (ZMod 3) 3).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor_of_certificate (ZMod 3) _ _ _ _ _
    ![0, 1, 2, 3, 4, 5, 6, 7, 8]
    ![0, 1, 0, 2, 1, 0, 2, 1, 2]
    ![0, 2, 2, 1, 1, 1, 0, 0, 2]
    (by decide +kernel)
    (Matrix.of ![![-1, 0, 0, 0, -1, 0, 0, 0, 1],
      ![0, -2, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 2, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -2, 0, 0, 0, 0, 0],
      ![-1, 0, 0, 0, 1, 0, 0, 0, -1],
      ![0, 0, 0, 0, 0, -2, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 2, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, -2, 0],
      ![1, 0, 0, 0, -1, 0, 0, 0, -1]])
    2 (by decide) (by decide +kernel)

end MatrixAlgebras.R002870
