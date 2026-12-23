import StructuredMatrixProducts.R002676.Main

/-! Over every field of characteristic zero, the product of two zero-diagonal skew-symmetric `2 × 2` matrices has border rank 1, by the bounds of `StructuredMatrixProducts.R002676`. -/

namespace StructuredMatrixProducts.R002677

open OpenTanuki

/-- Over every field of characteristic zero, the product of two zero-diagonal skew-symmetric `2 × 2` matrices has border rank 1. -/
theorem main (F : Type) [Field F] [CharZero F] :
    borderRank (structuredProduct (R := F) .skew .skew 2 2 2) = 1 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (StructuredMatrixProducts.R002676.tensorRank_le F)) (StructuredMatrixProducts.R002676.borderRank_ge F)

end StructuredMatrixProducts.R002677
