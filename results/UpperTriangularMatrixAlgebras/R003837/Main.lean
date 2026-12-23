import OpenTanuki.Catalogue.Schoolbook
import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the product of two upper triangular 5 × 5 matrices is
computed by a straight-line program with at most 70 operations, by evaluating each entry of the
product term by term. -/

namespace UpperTriangularMatrixAlgebras.R003837

open OpenTanuki

/-- Over the field with three elements, the multiplication of upper triangular 5 × 5 matrices has
total complexity at most 70. -/
theorem main :
    StraightLine.totalComplexity
      (Structured.upperTimesUpper (ZMod 3) 5).bilinearPolynomial ≤ 70 :=
  (Tensor.totalComplexity_le_schoolbook (Structured.upperTimesUpper ℤ 5) _
    (Structured.productTensor_apply_eq_cast (ZMod 3) _ _ _ _ _) (by decide +kernel)).trans
    (by decide +kernel)

end UpperTriangularMatrixAlgebras.R003837
