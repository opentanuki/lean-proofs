import StructuredMatrixProducts.R002802.Main

/-! Over the field with three elements, the product of an upper triangular `3 × 3` matrix and a lower triangular `3 × 3` matrix has tensor rank at least 9, by the certificate of `StructuredMatrixProducts.R002802`. -/

namespace StructuredMatrixProducts.R002808

open OpenTanuki

/-- Over the field with three elements, the product of an upper triangular `3 × 3` matrix and a lower triangular `3 × 3` matrix has tensor rank at least 9. -/
theorem main :
    9 ≤ tensorRank (structuredProduct (R := (ZMod 3)) .upper .lower 3 3 3) :=
  le_trans (by decide) ((StructuredMatrixProducts.R002802.borderRank_ge (ZMod 3)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002808
