import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, a straight-line program for the product of a symmetric and a
zero-diagonal skew-symmetric 5 × 5 matrix uses at least 24 operations, one for each of 24 linearly
independent outputs. -/

namespace MatrixAlgebras.R003170

open OpenTanuki

/-- Over the field with three elements, every program for the product of a symmetric and a
zero-diagonal skew-symmetric 5 × 5 matrix uses at least 24 operations. -/
theorem main :
    24 ≤ StraightLine.totalComplexity
      (Structured.symmetricTimesSkew (ZMod 3) 5).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor (ZMod 3) _ _ _ _ _
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
    ![4, 0, 0, 0, 0, 5, 8, 1, 1, 1, 6, 2, 11, 2, 2, 7, 3, 3, 13, 3, 8, 4, 4, 4]
    ![3, 0, 1, 2, 3, 0, 6, 1, 2, 3, 0, 0, 8, 2, 3, 0, 0, 1, 9, 3, 0, 0, 1, 2]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R003170
