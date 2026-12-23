import StructuredMatrixProducts.R002578.Main

/-! Over the field with three elements, the product of two symmetric `2 × 2` matrices has tensor rank 5, by the bounds of `StructuredMatrixProducts.R002578` and
`StructuredMatrixProducts.R002582`. -/

namespace StructuredMatrixProducts.R002588

open OpenTanuki

/-- Over the field with three elements, the product of two symmetric `2 × 2` matrices has tensor rank 5. -/
theorem main :
    tensorRank (structuredProduct (R := (ZMod 3)) .symmetric .symmetric 2 2 2) = 5 :=
  le_antisymm (StructuredMatrixProducts.R002578.tensorRank_le (ZMod 3) (by decide))
    ((StructuredMatrixProducts.R002582.borderRank_ge (ZMod 3)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002588
