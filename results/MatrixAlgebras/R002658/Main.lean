import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, a straight-line program for the product of an upper triangular
and a zero-diagonal skew-symmetric 2 × 2 matrix uses at least 3 operations, one for each of 3
linearly independent outputs. -/

namespace MatrixAlgebras.R002658

open OpenTanuki

/-- Over the field with two elements, every program for the product of an upper triangular and a
zero-diagonal skew-symmetric 2 × 2 matrix uses at least 3 operations. -/
theorem main :
    3 ≤ StraightLine.totalComplexity
      (Structured.upperTimesSkew (ZMod 2) 2).bilinearPolynomial :=
  Structured.le_totalComplexity_productTensor (ZMod 2) _ _ _ _ _
    ![0, 1, 2]
    ![1, 0, 2]
    ![0, 0, 0]
    (by decide +kernel) (by decide +kernel)

end MatrixAlgebras.R002658
