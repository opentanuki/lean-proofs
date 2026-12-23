import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, a straight-line program for the product of two upper
triangular 2 × 2 matrices uses at least 3 operations, one for each nonzero entry of the product. -/

namespace UpperTriangularMatrixAlgebras.R003800

open OpenTanuki

/-- Over the field with three elements, every program for the multiplication of upper triangular 2 ×
2 matrices uses at least 3 operations. -/
theorem main :
    3 ≤ StraightLine.totalComplexity
      (Structured.upperTimesUpper (ZMod 3) 2).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor (ZMod 3) _ _ _ _ _
    ![0, 1, 2]
    ![0, 0, 2]
    ![0, 1, 2]
    (by decide +kernel) (by decide +kernel)

end UpperTriangularMatrixAlgebras.R003800
