import StructuredMatrixProducts.R002860.Main

/-! Over every field of characteristic zero, the product of two zero-diagonal skew-symmetric `3 × 3` matrices has border rank 9, by the bounds of `StructuredMatrixProducts.R002860`. -/

namespace StructuredMatrixProducts.R002861

open OpenTanuki

/-- Over every field of characteristic zero, the product of two zero-diagonal skew-symmetric `3 × 3` matrices has border rank 9. -/
theorem main (F : Type) [Field F] [CharZero F] :
    borderRank (structuredProduct (R := F) .skew .skew 3 3 3) = 9 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (StructuredMatrixProducts.R002860.tensorRank_le F)) (StructuredMatrixProducts.R002860.borderRank_ge F two_ne_zero)

end StructuredMatrixProducts.R002861
