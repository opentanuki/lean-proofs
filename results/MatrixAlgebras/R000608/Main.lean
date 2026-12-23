import OpenTanuki.Catalogue.OneLayerBoundary

/-! Over every field, the one-layer boundary of the product of a 5 × 5 and a 5 × 6 matrix with
corner coefficient 1 is computed by a straight-line program with at most 110 operations, by
evaluating each output term by term. -/

namespace MatrixAlgebras.R000608

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨5, 5, 6⟩` with corner coefficient 1 has total
complexity at most 110. -/
theorem main (F : Type*) [Field F] :
    StraightLine.totalComplexity
      (Tensor.oneLayerBoundary F 4 4 5 1).bilinearPolynomial ≤ 110 :=
  (Tensor.totalComplexity_le_schoolbook (Tensor.oneLayerBoundary ℤ 4 4 5 1) _
    (Tensor.oneLayerBoundary_eq_cast F 4 4 5 (lamZ := 1) (by norm_num))
    (Tensor.oneLayerBoundary_zero_or_one 4 4 5 (by norm_num))).trans (by decide +kernel)

end MatrixAlgebras.R000608
