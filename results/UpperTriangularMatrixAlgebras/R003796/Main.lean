import OpenTanuki.Catalogue.Schoolbook
import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the product of two upper triangular 2 × 2 matrices is computed
by a straight-line program with at most 8 operations, by evaluating each entry of the product term
by term. -/

namespace UpperTriangularMatrixAlgebras.R003796

open OpenTanuki

/-- Over the field with two elements, the multiplication of upper triangular 2 × 2 matrices has
total complexity at most 8. -/
theorem main :
    StraightLine.totalComplexity
      (Structured.upperTimesUpper (ZMod 2) 2).bilinearPolynomial ≤ 8 :=
  (Tensor.totalComplexity_le_schoolbook (Structured.upperTimesUpper ℤ 2) _
    (Structured.productTensor_apply_eq_cast (ZMod 2) _ _ _ _ _) (by decide +kernel)).trans
    (by decide +kernel)

end UpperTriangularMatrixAlgebras.R003796
