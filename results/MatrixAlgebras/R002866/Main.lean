import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, a straight-line program for the product of two zero-diagonal
skew-symmetric 3 × 3 matrices uses at least 8 operations, one for each of 8 linearly independent
outputs. -/

namespace MatrixAlgebras.R002866

open OpenTanuki

/-- Over the field with two elements, every program for the product of two zero-diagonal
skew-symmetric 3 × 3 matrices uses at least 8 operations. -/
theorem main :
    8 ≤ StraightLine.totalComplexity
      (Structured.skewTimesSkew (ZMod 2) 3).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor (ZMod 2) _ _ _ _ _
    ![0, 1, 2, 3, 4, 5, 6, 7]
    ![1, 1, 0, 2, 2, 0, 2, 1]
    ![1, 2, 2, 1, 2, 1, 0, 0]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R002866
