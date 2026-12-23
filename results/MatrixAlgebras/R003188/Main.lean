import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, a straight-line program for the product of an upper
triangular 5 × 5 matrix and a dense 5 × 5 matrix uses at least 25 operations, one for each of 25
linearly independent outputs. -/

namespace MatrixAlgebras.R003188

open OpenTanuki

/-- Over the field with three elements, every program for the product of an upper triangular 5 × 5
matrix and a dense 5 × 5 matrix uses at least 25 operations. -/
theorem main :
    25 ≤ StraightLine.totalComplexity
      (Structured.upperTimesDense (ZMod 3) 5 5).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor (ZMod 3) _ _ _ _ _
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
    ![0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 9, 9, 9, 9, 9, 12, 12, 12, 12, 12, 14, 14, 14, 14, 14]
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R003188
