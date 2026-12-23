import StructuredMatrixProducts.R002742.Main

/-! Over the field with two elements, the product of two symmetric `3 × 3` matrices has tensor rank at least 10, by the certificate of `StructuredMatrixProducts.R002742`. -/

namespace StructuredMatrixProducts.R002748

open OpenTanuki

/-- Over the field with two elements, the product of two symmetric `3 × 3` matrices has tensor rank at least 10. -/
theorem main :
    10 ≤ tensorRank (structuredProduct (R := (ZMod 2)) .symmetric .symmetric 3 3 3) :=
  le_trans (by decide) ((StructuredMatrixProducts.R002742.borderRank_ge (ZMod 2)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002748
