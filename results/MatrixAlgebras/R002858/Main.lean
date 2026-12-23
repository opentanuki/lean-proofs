import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, a straight-line program for the product of a zero-diagonal
skew-symmetric 3 × 3 matrix and a dense 3 × 3 matrix uses at least 9 operations, one for each of 9
linearly independent outputs. -/

namespace MatrixAlgebras.R002858

open OpenTanuki

/-- Over the field with two elements, every program for the product of a zero-diagonal
skew-symmetric 3 × 3 matrix and a dense 3 × 3 matrix uses at least 9 operations. -/
theorem main :
    9 ≤ StraightLine.totalComplexity
      (Structured.skewTimesDense (ZMod 2) 3 3).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor (ZMod 2) _ _ _ _ _
    ![0, 1, 2, 3, 4, 5, 6, 7, 8]
    ![0, 0, 0, 0, 0, 0, 1, 1, 1]
    ![3, 4, 5, 0, 1, 2, 0, 1, 2]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R002858
