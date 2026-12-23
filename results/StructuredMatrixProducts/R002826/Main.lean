import StructuredMatrixProducts.R002814.Main

/-! Over the field with three elements, the product of an upper triangular `3 × 3` matrix and a symmetric `3 × 3` matrix has tensor rank at least 10, by the certificate of `StructuredMatrixProducts.R002814`. -/

namespace StructuredMatrixProducts.R002826

open OpenTanuki

/-- Over the field with three elements, the product of an upper triangular `3 × 3` matrix and a symmetric `3 × 3` matrix has tensor rank at least 10. -/
theorem main :
    10 ≤ tensorRank (structuredProduct (R := (ZMod 3)) .upper .symmetric 3 3 3) :=
  le_trans (by decide) ((StructuredMatrixProducts.R002814.borderRank_ge (ZMod 3)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002826
