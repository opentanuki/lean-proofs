import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, a straight-line program for the product of an upper triangular
and a zero-diagonal skew-symmetric 3 × 3 matrix uses at least 8 operations, one for each of 8
linearly independent outputs. -/

namespace MatrixAlgebras.R002842

open OpenTanuki

/-- Over the field with two elements, every program for the product of an upper triangular and a
zero-diagonal skew-symmetric 3 × 3 matrix uses at least 8 operations. -/
theorem main :
    8 ≤ StraightLine.totalComplexity
      (Structured.upperTimesSkew (ZMod 2) 3).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor (ZMod 2) _ _ _ _ _
    ![0, 1, 2, 3, 4, 5, 6, 7]
    ![1, 0, 0, 3, 4, 3, 5, 5]
    ![0, 0, 1, 0, 2, 2, 1, 2]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R002842
