import OpenTanuki.Catalogue.SignedSchoolbook

/-! Over every field of characteristic zero, the product of a diagonal-plus-skew 5 × 5 matrix and a
dense 5 × 5 matrix is computed by a straight-line program with at most 250 operations, one product
and one addition, subtraction, or change of sign for each term of the expansion. -/

namespace MatrixAlgebras.R003087

open OpenTanuki

/-- Over every field of characteristic zero, the product of a diagonal-plus-skew 5 × 5 matrix and a
dense 5 × 5 matrix has total complexity at most 250. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    StraightLine.totalComplexity
      (Structured.diagSkewTimesDense F 5 5).bilinearPolynomial ≤ 250 :=
  (Tensor.totalComplexity_le_signedSchoolbook (Structured.diagSkewTimesDense ℤ 5 5) _
    (Structured.productTensor_apply_eq_cast F _ _ _ _ _) (by decide +kernel)).trans
    (by decide +kernel)

end MatrixAlgebras.R003087
