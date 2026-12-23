import OpenTanuki.Catalogue.OneLayerBoundary

/-! Over every field, the one-layer boundary of the product of a 2 × 5 and a 5 × 5 matrix with
corner coefficient 1 is computed by a straight-line program with at most 58 operations, by
evaluating each output term by term. -/

namespace MatrixAlgebras.R000438

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨2, 5, 5⟩` with corner coefficient 1 has total
complexity at most 58. -/
theorem main (F : Type*) [Field F] :
    StraightLine.totalComplexity
      (Tensor.oneLayerBoundary F 1 4 4 1).bilinearPolynomial ≤ 58 :=
  (Tensor.totalComplexity_le_schoolbook (Tensor.oneLayerBoundary ℤ 1 4 4 1) _
    (Tensor.oneLayerBoundary_eq_cast F 1 4 4 (lamZ := 1) (by norm_num))
    (Tensor.oneLayerBoundary_zero_or_one 1 4 4 (by norm_num))).trans (by decide +kernel)

end MatrixAlgebras.R000438
