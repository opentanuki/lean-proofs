import OpenTanuki.Catalogue.SignedSchoolbook
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the product of a diagonal-plus-skew 4 × 4 matrix and a dense
4 × 4 matrix is computed by a straight-line program with at most 128 operations, one product and one
addition, subtraction, or change of sign for each term of the expansion. -/

namespace MatrixAlgebras.R002883

open OpenTanuki

/-- Over the field with three elements, the product of a diagonal-plus-skew 4 × 4 matrix and a dense
4 × 4 matrix has total complexity at most 128. -/
theorem main :
    StraightLine.totalComplexity
      (Structured.diagSkewTimesDense (ZMod 3) 4 4).bilinearPolynomial ≤ 128 :=
  (Tensor.totalComplexity_le_signedSchoolbook (Structured.diagSkewTimesDense ℤ 4 4) _
    (Structured.productTensor_apply_eq_cast (ZMod 3) _ _ _ _ _) (by decide +kernel)).trans
    (by decide +kernel)

end MatrixAlgebras.R002883
