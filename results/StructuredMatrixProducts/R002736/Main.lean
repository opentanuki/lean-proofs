import StructuredMatrixProducts.R002730.Main

/-! Over the field with three elements, the product of a symmetric `3 × 3` matrix and a diagonal-plus-skew `3 × 3` matrix has tensor rank at least 10, by the certificate of `StructuredMatrixProducts.R002730`. -/

namespace StructuredMatrixProducts.R002736

open OpenTanuki

/-- Over the field with three elements, the product of a symmetric `3 × 3` matrix and a diagonal-plus-skew `3 × 3` matrix has tensor rank at least 10. -/
theorem main :
    10 ≤ tensorRank (structuredProduct (R := (ZMod 3)) .symmetric .diagSkew 3 3 3) :=
  le_trans (by decide) ((StructuredMatrixProducts.R002730.borderRank_ge (ZMod 3)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002736
