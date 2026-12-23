import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, a straight-line program for the product of an upper
triangular and a diagonal-plus-skew 4 × 4 matrix uses at least 16 operations, one for each of 16
linearly independent outputs. -/

namespace MatrixAlgebras.R002990

open OpenTanuki

/-- Over the field with three elements, every program for the product of an upper triangular and a
diagonal-plus-skew 4 × 4 matrix uses at least 16 operations. -/
theorem main :
    16 ≤ StraightLine.totalComplexity
      (Structured.upperTimesDiagSkew (ZMod 3) 4).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor (ZMod 3) _ _ _ _ _
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
    ![0, 0, 0, 0, 4, 4, 4, 4, 7, 7, 7, 7, 9, 9, 9, 9]
    ![0, 1, 2, 3, 1, 4, 5, 6, 2, 5, 7, 8, 3, 6, 8, 9]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R002990
