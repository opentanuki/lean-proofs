import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, a straight-line program for the product of two zero-diagonal
skew-symmetric 4 × 4 matrices uses at least 15 operations, one for each of 15 linearly independent
outputs. -/

namespace MatrixAlgebras.R003074

open OpenTanuki

/-- Over the field with two elements, every program for the product of two zero-diagonal
skew-symmetric 4 × 4 matrices uses at least 15 operations. -/
theorem main :
    15 ≤ StraightLine.totalComplexity
      (Structured.skewTimesSkew (ZMod 2) 4).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor (ZMod 2) _ _ _ _ _
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
    ![2, 1, 0, 0, 3, 4, 0, 0, 3, 1, 5, 1, 4, 2, 2]
    ![2, 3, 3, 4, 1, 4, 1, 2, 0, 0, 5, 2, 0, 0, 1]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R003074
