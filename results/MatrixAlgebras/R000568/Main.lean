import OpenTanuki.Catalogue.OneLayerBoundary

/-! Over every field, the one-layer boundary of the product of a 4 × 4 and a 4 × 6 matrix with
corner coefficient 1 is computed by a straight-line program with at most 78 operations, by
evaluating each output term by term. -/

namespace MatrixAlgebras.R000568

open OpenTanuki

/-- Over every field, the one-layer boundary of `⟨4, 4, 6⟩` with corner coefficient 1 has total
complexity at most 78. -/
theorem main (F : Type*) [Field F] :
    StraightLine.totalComplexity
      (Tensor.oneLayerBoundary F 3 3 5 1).bilinearPolynomial ≤ 78 :=
  (Tensor.totalComplexity_le_schoolbook (Tensor.oneLayerBoundary ℤ 3 3 5 1) _
    (Tensor.oneLayerBoundary_eq_cast F 3 3 5 (lamZ := 1) (by norm_num))
    (Tensor.oneLayerBoundary_zero_or_one 3 3 5 (by norm_num))).trans (by decide +kernel)

end MatrixAlgebras.R000568
