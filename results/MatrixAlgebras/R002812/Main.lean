import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, a straight-line program for the product of an upper
triangular and a lower triangular 3 × 3 matrix uses at least 9 operations, one for each of 9
linearly independent outputs. -/

namespace MatrixAlgebras.R002812

open OpenTanuki

/-- Over the field with three elements, every program for the product of an upper triangular and a
lower triangular 3 × 3 matrix uses at least 9 operations. -/
theorem main :
    9 ≤ StraightLine.totalComplexity
      (Structured.upperTimesLower (ZMod 3) 3).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor (ZMod 3) _ _ _ _ _
    ![0, 1, 2, 3, 4, 5, 6, 7, 8]
    ![0, 1, 2, 3, 3, 4, 5, 5, 5]
    ![0, 2, 5, 1, 2, 5, 3, 4, 5]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R002812
