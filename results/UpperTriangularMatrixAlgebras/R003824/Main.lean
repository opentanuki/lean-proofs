import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, a straight-line program for the product of two upper
triangular 4 × 4 matrices uses at least 10 operations, one for each nonzero entry of the product. -/

namespace UpperTriangularMatrixAlgebras.R003824

open OpenTanuki

/-- Over the field with three elements, every program for the multiplication of upper triangular 4 ×
4 matrices uses at least 10 operations. -/
theorem main :
    10 ≤ StraightLine.totalComplexity
      (Structured.upperTimesUpper (ZMod 3) 4).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor (ZMod 3) _ _ _ _ _
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    ![0, 0, 0, 0, 4, 4, 4, 7, 7, 9]
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    (by decide +kernel) (by decide +kernel)

end UpperTriangularMatrixAlgebras.R003824
