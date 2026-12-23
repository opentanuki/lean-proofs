import OpenTanuki.Catalogue.Schoolbook
import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the product of two upper triangular 3 × 3 matrices is
computed by a straight-line program with at most 20 operations, by evaluating each entry of the
product term by term. -/

namespace UpperTriangularMatrixAlgebras.R003813

open OpenTanuki

/-- Over the field with three elements, the multiplication of upper triangular 3 × 3 matrices has
total complexity at most 20. -/
theorem main :
    StraightLine.totalComplexity
      (Structured.upperTimesUpper (ZMod 3) 3).bilinearPolynomial ≤ 20 :=
  (Tensor.totalComplexity_le_schoolbook (Structured.upperTimesUpper ℤ 3) _
    (Structured.productTensor_apply_eq_cast (ZMod 3) _ _ _ _ _) (by decide +kernel)).trans
    (by decide +kernel)

end UpperTriangularMatrixAlgebras.R003813
