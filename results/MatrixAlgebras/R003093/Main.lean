import OpenTanuki.Catalogue.SignedSchoolbook
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the product of a diagonal-plus-skew 5 × 5 matrix and a dense
5 × 5 matrix is computed by a straight-line program with at most 250 operations, one product and one
addition, subtraction, or change of sign for each term of the expansion. -/

namespace MatrixAlgebras.R003093

open OpenTanuki

/-- Over the field with three elements, the product of a diagonal-plus-skew 5 × 5 matrix and a dense
5 × 5 matrix has total complexity at most 250. -/
theorem main :
    StraightLine.totalComplexity
      (Structured.diagSkewTimesDense (ZMod 3) 5 5).bilinearPolynomial ≤ 250 :=
  (Tensor.totalComplexity_le_signedSchoolbook (Structured.diagSkewTimesDense ℤ 5 5) _
    (Structured.productTensor_apply_eq_cast (ZMod 3) _ _ _ _ _) (by decide +kernel)).trans
    (by decide +kernel)

end MatrixAlgebras.R003093
