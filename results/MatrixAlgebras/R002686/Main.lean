import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, a straight-line program for the product of two zero-diagonal
skew-symmetric 2 × 2 matrices uses at least 1 operations, one for each of 1 linearly independent
outputs. -/

namespace MatrixAlgebras.R002686

open OpenTanuki

/-- Over the field with three elements, every program for the product of two zero-diagonal
skew-symmetric 2 × 2 matrices uses at least 1 operations. -/
theorem main :
    1 ≤ StraightLine.totalComplexity
      (Structured.skewTimesSkew (ZMod 3) 2).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor (ZMod 3) _ _ _ _ _
    ![0]
    ![0]
    ![0]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R002686
