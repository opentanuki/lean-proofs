import OpenTanuki.Catalogue.Schoolbook
import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the product of two upper triangular 3 × 3 matrices is computed by a
straight-line program with at most 14 operations, by evaluating each entry of the product term by
term. -/

namespace UpperTriangularMatrixAlgebras.R003439

open OpenTanuki

/-- Over the complex numbers, the multiplication of upper triangular 3 × 3 matrices has total
complexity at most 14. -/
theorem main :
    StraightLine.totalComplexity
      (Structured.upperTimesUpper ℂ 3).bilinearPolynomial ≤ 14 :=
  (Tensor.totalComplexity_le_schoolbook (Structured.upperTimesUpper ℤ 3) _
    (Structured.productTensor_apply_eq_cast ℂ _ _ _ _ _) (by decide +kernel)).trans
    (by decide +kernel)

end UpperTriangularMatrixAlgebras.R003439
