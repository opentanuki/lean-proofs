import OpenTanuki.Catalogue.OneLayerBoundary

/-! Over every field, the one-layer boundary of the product of a 2 × 4 and a 4 × 5 matrix with
corner coefficient 0 is computed by a straight-line program with at most 44 operations, by
evaluating each output term by term. -/

namespace MatrixAlgebras.R000423

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨2, 4, 5⟩` with corner coefficient 0 has total
complexity at most 44. -/
theorem main (F : Type*) [Field F] :
    StraightLine.totalComplexity
      (Tensor.oneLayerBoundary F 1 3 4 0).bilinearPolynomial ≤ 44 :=
  (Tensor.totalComplexity_le_schoolbook (Tensor.oneLayerBoundary ℤ 1 3 4 0) _
    (Tensor.oneLayerBoundary_eq_cast F 1 3 4 (lamZ := 0) (by norm_num))
    (Tensor.oneLayerBoundary_zero_or_one 1 3 4 (by norm_num))).trans (by decide +kernel)

end MatrixAlgebras.R000423
