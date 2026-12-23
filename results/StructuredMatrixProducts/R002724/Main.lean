import StructuredMatrixProducts.R002712.Main

/-! Over the field with three elements, the product of a symmetric `3 × 3` matrix and a dense `3 × 3` matrix has tensor rank at least 15, by the certificate of `StructuredMatrixProducts.R002712`. -/

namespace StructuredMatrixProducts.R002724

open OpenTanuki

/-- Over the field with three elements, the product of a symmetric `3 × 3` matrix and a dense `3 × 3` matrix has tensor rank at least 15. -/
theorem main :
    15 ≤ tensorRank (structuredProduct (R := (ZMod 3)) .symmetric .dense 3 3 3) :=
  le_trans (by decide) ((StructuredMatrixProducts.R002712.borderRank_ge (ZMod 3)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002724
