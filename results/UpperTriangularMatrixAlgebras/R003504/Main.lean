import OpenTanuki.Catalogue.Schoolbook
import OpenTanuki.Catalogue.StructuredProducts
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the product of two upper triangular 4 × 4 matrices is computed by a
straight-line program with at most 30 operations, by evaluating each entry of the product term by
term. -/

namespace UpperTriangularMatrixAlgebras.R003504

open OpenTanuki

/-- Over the complex numbers, the multiplication of upper triangular 4 × 4 matrices has total
complexity at most 30. -/
theorem main :
    StraightLine.totalComplexity
      (Structured.upperTimesUpper ℂ 4).bilinearPolynomial ≤ 30 :=
  (Tensor.totalComplexity_le_schoolbook (Structured.upperTimesUpper ℤ 4) _
    (Structured.productTensor_apply_eq_cast ℂ _ _ _ _ _) (by decide +kernel)).trans
    (by decide +kernel)

end UpperTriangularMatrixAlgebras.R003504
