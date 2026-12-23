import OpenTanuki.Catalogue.OneLayerBoundary

/-! Over every field, the one-layer boundary of the product of a 2 × 3 and a 3 × 3 matrix with
corner coefficient 1 is computed by a straight-line program with at most 22 operations, by
evaluating each output term by term. -/

namespace MatrixAlgebras.R000368

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨2, 3, 3⟩` with corner coefficient 1 has total
complexity at most 22. -/
theorem main (F : Type*) [Field F] :
    StraightLine.totalComplexity
      (Tensor.oneLayerBoundary F 1 2 2 1).bilinearPolynomial ≤ 22 :=
  (Tensor.totalComplexity_le_schoolbook (Tensor.oneLayerBoundary ℤ 1 2 2 1) _
    (Tensor.oneLayerBoundary_eq_cast F 1 2 2 (lamZ := 1) (by norm_num))
    (Tensor.oneLayerBoundary_zero_or_one 1 2 2 (by norm_num))).trans (by decide +kernel)

end MatrixAlgebras.R000368
