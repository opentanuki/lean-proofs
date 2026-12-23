import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, a straight-line program for the product of an upper
triangular and a lower triangular 4 × 4 matrix uses at least 16 operations, one for each of 16
linearly independent outputs. -/

namespace MatrixAlgebras.R003008

open OpenTanuki

/-- Over the field with three elements, every program for the product of an upper triangular and a
lower triangular 4 × 4 matrix uses at least 16 operations. -/
theorem main :
    16 ≤ StraightLine.totalComplexity
      (Structured.upperTimesLower (ZMod 3) 4).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor (ZMod 3) _ _ _ _ _
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
    ![0, 1, 2, 3, 4, 4, 5, 6, 7, 7, 7, 8, 9, 9, 9, 9]
    ![0, 2, 5, 9, 1, 2, 5, 9, 3, 4, 5, 9, 6, 7, 8, 9]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R003008
