import StructuredMatrixProducts.R002592.Main

/-! Over every field of characteristic zero, the product of a symmetric `2 × 2` matrix and a zero-diagonal skew-symmetric `2 × 2` matrix has border rank 3, by the bounds of `StructuredMatrixProducts.R002592`. -/

namespace StructuredMatrixProducts.R002593

open OpenTanuki

/-- Over every field of characteristic zero, the product of a symmetric `2 × 2` matrix and a zero-diagonal skew-symmetric `2 × 2` matrix has border rank 3. -/
theorem main (F : Type) [Field F] [CharZero F] :
    borderRank (structuredProduct (R := F) .symmetric .skew 2 2 2) = 3 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (StructuredMatrixProducts.R002592.tensorRank_le F)) (StructuredMatrixProducts.R002592.borderRank_ge F)

end StructuredMatrixProducts.R002593
