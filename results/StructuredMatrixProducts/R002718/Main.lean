import StructuredMatrixProducts.R002712.Main

/-! Over the field with two elements, the product of a symmetric `3 × 3` matrix and a dense `3 × 3` matrix has tensor rank at least 14, by the certificate of `StructuredMatrixProducts.R002712`. -/

namespace StructuredMatrixProducts.R002718

open OpenTanuki

/-- Over the field with two elements, the product of a symmetric `3 × 3` matrix and a dense `3 × 3` matrix has tensor rank at least 14. -/
theorem main :
    14 ≤ tensorRank (structuredProduct (R := (ZMod 2)) .symmetric .dense 3 3 3) :=
  le_trans (by decide) ((StructuredMatrixProducts.R002712.borderRank_ge (ZMod 2)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002718
