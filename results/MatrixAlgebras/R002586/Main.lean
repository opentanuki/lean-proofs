import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, a straight-line program for the product of two symmetric 2 × 2
matrices uses at least 4 operations, one for each of 4 linearly independent outputs. -/

namespace MatrixAlgebras.R002586

open OpenTanuki

/-- Over the field with two elements, every program for the product of two symmetric 2 × 2 matrices
uses at least 4 operations. -/
theorem main :
    4 ≤ StraightLine.totalComplexity
      (Structured.symmetricTimesSymmetric (ZMod 2) 2).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor (ZMod 2) _ _ _ _ _
    ![0, 1, 2, 3]
    ![0, 0, 1, 2]
    ![0, 1, 0, 2]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R002586
