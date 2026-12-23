import StructuredMatrixProducts.R002578.Main

/-! Over the field with three elements, the product of two symmetric `2 × 2` matrices has border rank 5, by the bounds of `StructuredMatrixProducts.R002578` and
`StructuredMatrixProducts.R002582`. -/

namespace StructuredMatrixProducts.R002589

open OpenTanuki

/-- Over the field with three elements, the product of two symmetric `2 × 2` matrices has border rank 5. -/
theorem main :
    borderRank (structuredProduct (R := (ZMod 3)) .symmetric .symmetric 2 2 2) = 5 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (StructuredMatrixProducts.R002578.tensorRank_le (ZMod 3) (by decide)))
    (StructuredMatrixProducts.R002582.borderRank_ge (ZMod 3))

end StructuredMatrixProducts.R002589
