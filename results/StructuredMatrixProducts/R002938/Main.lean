import StructuredMatrixProducts.R002926.Main

/-! Over the field with three elements, the product of two symmetric `4 × 4` matrices has tensor rank at least 17, by the certificate of `StructuredMatrixProducts.R002926`. -/

namespace StructuredMatrixProducts.R002938

open OpenTanuki

/-- Over the field with three elements, the product of two symmetric `4 × 4` matrices has tensor rank at least 17. -/
theorem main :
    17 ≤ tensorRank (structuredProduct (R := (ZMod 3)) .symmetric .symmetric 4 4 4) :=
  le_trans (by decide) ((StructuredMatrixProducts.R002926.borderRank_ge (ZMod 3)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002938
