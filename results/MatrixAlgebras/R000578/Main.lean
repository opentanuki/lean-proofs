import OpenTanuki.Catalogue.OneLayerBoundary

/-! Over every field, the one-layer boundary of the product of a 4 × 5 and a 5 × 5 matrix with
corner coefficient 1 is computed by a straight-line program with at most 84 operations, by
evaluating each output term by term. -/

namespace MatrixAlgebras.R000578

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨4, 5, 5⟩` with corner coefficient 1 has total
complexity at most 84. -/
theorem main (F : Type*) [Field F] :
    StraightLine.totalComplexity
      (Tensor.oneLayerBoundary F 3 4 4 1).bilinearPolynomial ≤ 84 :=
  (Tensor.totalComplexity_le_schoolbook (Tensor.oneLayerBoundary ℤ 3 4 4 1) _
    (Tensor.oneLayerBoundary_eq_cast F 3 4 4 (lamZ := 1) (by norm_num))
    (Tensor.oneLayerBoundary_zero_or_one 3 4 4 (by norm_num))).trans (by decide +kernel)

end MatrixAlgebras.R000578
