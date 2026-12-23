import StructuredMatrixProducts.R002578.Main

/-! Over every field of characteristic zero, the product of two symmetric `2 × 2` matrices has border rank 5, by the bounds of `StructuredMatrixProducts.R002578` and
`StructuredMatrixProducts.R002582`. -/

namespace StructuredMatrixProducts.R002579

open OpenTanuki

/-- Over every field of characteristic zero, the product of two symmetric `2 × 2` matrices has border rank 5. -/
theorem main (F : Type) [Field F] [CharZero F] :
    borderRank (structuredProduct (R := F) .symmetric .symmetric 2 2 2) = 5 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (StructuredMatrixProducts.R002578.tensorRank_le F two_ne_zero))
    (StructuredMatrixProducts.R002582.borderRank_ge F)

end StructuredMatrixProducts.R002579
