import OpenTanuki.Catalogue.Schoolbook
import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the product of two upper triangular 2 × 2 matrices is computed by a
straight-line program with at most 5 operations, by evaluating each entry of the product term by
term. -/

namespace UpperTriangularMatrixAlgebras.R004144

open OpenTanuki

/-- Over the complex numbers, the multiplication of upper triangular 2 × 2 matrices has total
complexity at most 5. -/
theorem main :
    StraightLine.totalComplexity
      (Structured.upperTimesUpper ℂ 2).bilinearPolynomial ≤ 5 :=
  (Tensor.totalComplexity_le_schoolbook (Structured.upperTimesUpper ℤ 2) _
    (Structured.productTensor_apply_eq_cast ℂ _ _ _ _ _) (by decide +kernel)).trans
    (by decide +kernel)

end UpperTriangularMatrixAlgebras.R004144
