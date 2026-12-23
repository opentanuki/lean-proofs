import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, a straight-line program for the product of two upper
triangular 2 × 2 matrices uses at least 3 operations, one for each nonzero entry of the product. -/

namespace UpperTriangularMatrixAlgebras.R003795

open OpenTanuki

/-- Over the field with two elements, every program for the multiplication of upper triangular 2 × 2
matrices uses at least 3 operations. -/
theorem main :
    3 ≤ StraightLine.totalComplexity
      (Structured.upperTimesUpper (ZMod 2) 2).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor (ZMod 2) _ _ _ _ _
    ![0, 1, 2]
    ![0, 0, 2]
    ![0, 1, 2]
    (by decide +kernel) (by decide +kernel)

end UpperTriangularMatrixAlgebras.R003795
