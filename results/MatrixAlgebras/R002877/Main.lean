import OpenTanuki.Catalogue.SignedSchoolbook

/-! Over every field of characteristic zero, the product of a diagonal-plus-skew 4 × 4 matrix and a
dense 4 × 4 matrix is computed by a straight-line program with at most 128 operations, one product
and one addition, subtraction, or change of sign for each term of the expansion. -/

namespace MatrixAlgebras.R002877

open OpenTanuki

/-- Over every field of characteristic zero, the product of a diagonal-plus-skew 4 × 4 matrix and a
dense 4 × 4 matrix has total complexity at most 128. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    StraightLine.totalComplexity
      (Structured.diagSkewTimesDense F 4 4).bilinearPolynomial ≤ 128 :=
  (Tensor.totalComplexity_le_signedSchoolbook (Structured.diagSkewTimesDense ℤ 4 4) _
    (Structured.productTensor_apply_eq_cast F _ _ _ _ _) (by decide +kernel)).trans
    (by decide +kernel)

end MatrixAlgebras.R002877
