import OpenTanuki.Catalogue.SignedSchoolbook
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the product of two strictly upper triangular 4 × 4 matrices is
computed by a straight-line program with at most 5 operations, by evaluating each entry of the
product term by term. -/

namespace StrictlyUpperTriangularMatrixAlgebras.R003430

open OpenTanuki

/-- Over the complex numbers, the multiplication of strictly upper triangular 4 × 4 matrices has
total complexity at most 5. -/
theorem main :
    StraightLine.totalComplexity
      (Tensor.strictUpperTimesStrictUpper ℂ 4).bilinearPolynomial ≤ 5 :=
  (Tensor.totalComplexity_le_schoolbook (Tensor.strictUpperTimesStrictUpper ℤ 4) _
    (Structured.productTensor_apply_eq_cast ℂ _ _ _ _ _) (by decide +kernel)).trans
    (by decide +kernel)

end StrictlyUpperTriangularMatrixAlgebras.R003430
