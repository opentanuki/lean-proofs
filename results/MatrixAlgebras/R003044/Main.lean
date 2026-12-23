import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, a straight-line program for the product of an upper
triangular and a zero-diagonal skew-symmetric 4 × 4 matrix uses at least 15 operations, one for each
of 15 linearly independent outputs. -/

namespace MatrixAlgebras.R003044

open OpenTanuki

/-- Over the field with three elements, every program for the product of an upper triangular and a
zero-diagonal skew-symmetric 4 × 4 matrix uses at least 15 operations. -/
theorem main :
    15 ≤ StraightLine.totalComplexity
      (Structured.upperTimesSkew (ZMod 3) 4).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor (ZMod 3) _ _ _ _ _
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
    ![1, 0, 0, 0, 4, 5, 4, 4, 7, 7, 8, 7, 9, 9, 9]
    ![0, 0, 1, 2, 0, 3, 3, 4, 1, 3, 5, 5, 2, 4, 5]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R003044
