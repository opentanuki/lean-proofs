import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, a straight-line program for the product of two upper
triangular 5 × 5 matrices uses at least 15 operations, one for each nonzero entry of the product. -/

namespace UpperTriangularMatrixAlgebras.R003830

open OpenTanuki

/-- Over the field with two elements, every program for the multiplication of upper triangular 5 × 5
matrices uses at least 15 operations. -/
theorem main :
    15 ≤ StraightLine.totalComplexity
      (Structured.upperTimesUpper (ZMod 2) 5).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor (ZMod 2) _ _ _ _ _
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
    ![0, 0, 0, 0, 0, 5, 5, 5, 5, 9, 9, 9, 12, 12, 14]
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
    (by decide +kernel) (by decide +kernel)

end UpperTriangularMatrixAlgebras.R003830
