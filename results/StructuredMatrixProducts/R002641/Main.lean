import StructuredMatrixProducts.R002640.Main

/-! Over every field of characteristic zero, the product of an upper triangular `2 × 2` matrix and a symmetric `2 × 2` matrix has border rank 5, by the bounds of `StructuredMatrixProducts.R002640`. -/

namespace StructuredMatrixProducts.R002641

open OpenTanuki

/-- Over every field of characteristic zero, the product of an upper triangular `2 × 2` matrix and a symmetric `2 × 2` matrix has border rank 5. -/
theorem main (F : Type) [Field F] [CharZero F] :
    borderRank (structuredProduct (R := F) .upper .symmetric 2 2 2) = 5 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (StructuredMatrixProducts.R002640.tensorRank_le F)) (StructuredMatrixProducts.R002640.borderRank_ge F)

end StructuredMatrixProducts.R002641
