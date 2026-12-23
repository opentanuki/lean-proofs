import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, a straight-line program for the product of two upper
triangular 3 × 3 matrices uses at least 6 operations, one for each nonzero entry of the product. -/

namespace UpperTriangularMatrixAlgebras.R003812

open OpenTanuki

/-- Over the field with three elements, every program for the multiplication of upper triangular 3 ×
3 matrices uses at least 6 operations. -/
theorem main :
    6 ≤ StraightLine.totalComplexity
      (Structured.upperTimesUpper (ZMod 3) 3).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor (ZMod 3) _ _ _ _ _
    ![0, 1, 2, 3, 4, 5]
    ![0, 0, 0, 3, 3, 5]
    ![0, 1, 2, 3, 4, 5]
    (by decide +kernel) (by decide +kernel)

end UpperTriangularMatrixAlgebras.R003812
