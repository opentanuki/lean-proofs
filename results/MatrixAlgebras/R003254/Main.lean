import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, a straight-line program for the product of an upper
triangular and a zero-diagonal skew-symmetric 5 × 5 matrix uses at least 24 operations, one for each
of 24 linearly independent outputs. -/

namespace MatrixAlgebras.R003254

open OpenTanuki

/-- Over the field with three elements, every program for the product of an upper triangular and a
zero-diagonal skew-symmetric 5 × 5 matrix uses at least 24 operations. -/
theorem main :
    24 ≤ StraightLine.totalComplexity
      (Structured.upperTimesSkew (ZMod 3) 5).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor (ZMod 3) _ _ _ _ _
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
    ![1, 0, 0, 0, 0, 5, 6, 5, 5, 5, 9, 9, 10, 9, 9, 12, 12, 12, 13, 12, 14, 14, 14, 14]
    ![0, 0, 1, 2, 3, 0, 4, 4, 5, 6, 1, 4, 7, 7, 8, 2, 5, 7, 9, 9, 3, 6, 8, 9]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R003254
