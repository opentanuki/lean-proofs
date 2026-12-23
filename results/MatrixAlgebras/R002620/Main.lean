import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, a straight-line program for the product of an upper
triangular 2 × 2 matrix and a dense 2 × 2 matrix uses at least 4 operations, one for each of 4
linearly independent outputs. -/

namespace MatrixAlgebras.R002620

open OpenTanuki

/-- Over the field with three elements, every program for the product of an upper triangular 2 × 2
matrix and a dense 2 × 2 matrix uses at least 4 operations. -/
theorem main :
    4 ≤ StraightLine.totalComplexity
      (Structured.upperTimesDense (ZMod 3) 2 2).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor (ZMod 3) _ _ _ _ _
    ![0, 1, 2, 3]
    ![0, 0, 2, 2]
    ![0, 1, 2, 3]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R002620
