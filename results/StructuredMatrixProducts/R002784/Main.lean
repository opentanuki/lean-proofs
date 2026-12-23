import StructuredMatrixProducts.R002772.Main

/-! Over the field with three elements, the product of an upper triangular `3 × 3` matrix and a dense `3 × 3` matrix has tensor rank at least 12, by the certificate of `StructuredMatrixProducts.R002772`. -/

namespace StructuredMatrixProducts.R002784

open OpenTanuki

/-- Over the field with three elements, the product of an upper triangular `3 × 3` matrix and a dense `3 × 3` matrix has tensor rank at least 12. -/
theorem main :
    12 ≤ tensorRank (structuredProduct (R := (ZMod 3)) .upper .dense 3 3 3) :=
  le_trans (by decide) ((StructuredMatrixProducts.R002772.borderRank_ge (ZMod 3)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002784
