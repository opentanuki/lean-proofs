import OpenTanuki.Catalogue.OneLayerBoundary

/-! Over every field, the one-layer boundary of the product of a 2 × 3 and a 3 × 5 matrix with
corner coefficient 1 is computed by a straight-line program with at most 34 operations, by
evaluating each output term by term. -/

namespace MatrixAlgebras.R000388

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨2, 3, 5⟩` with corner coefficient 1 has total
complexity at most 34. -/
theorem main (F : Type*) [Field F] :
    StraightLine.totalComplexity
      (Tensor.oneLayerBoundary F 1 2 4 1).bilinearPolynomial ≤ 34 :=
  (Tensor.totalComplexity_le_schoolbook (Tensor.oneLayerBoundary ℤ 1 2 4 1) _
    (Tensor.oneLayerBoundary_eq_cast F 1 2 4 (lamZ := 1) (by norm_num))
    (Tensor.oneLayerBoundary_zero_or_one 1 2 4 (by norm_num))).trans (by decide +kernel)

end MatrixAlgebras.R000388
