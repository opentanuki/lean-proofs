import OpenTanuki.Catalogue.OneLayerBoundary

/-! Over every field, the one-layer boundary of the product of a 3 × 3 and a 3 × 4 matrix with
corner coefficient 0 is computed by a straight-line program with at most 34 operations, by
evaluating each output term by term. -/

namespace MatrixAlgebras.R000473

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨3, 3, 4⟩` with corner coefficient 0 has total
complexity at most 34. -/
theorem main (F : Type*) [Field F] :
    StraightLine.totalComplexity
      (Tensor.oneLayerBoundary F 2 2 3 0).bilinearPolynomial ≤ 34 :=
  (Tensor.totalComplexity_le_schoolbook (Tensor.oneLayerBoundary ℤ 2 2 3 0) _
    (Tensor.oneLayerBoundary_eq_cast F 2 2 3 (lamZ := 0) (by norm_num))
    (Tensor.oneLayerBoundary_zero_or_one 2 2 3 (by norm_num))).trans (by decide +kernel)

end MatrixAlgebras.R000473
