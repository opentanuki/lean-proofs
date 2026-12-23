import StructuredMatrixProducts.R002564.Main

/-! Over every field of characteristic zero, the product of a symmetric `2 × 2` matrix and a dense `2 × 2` matrix has border rank 6, by the bounds of `StructuredMatrixProducts.R002564`. -/

namespace StructuredMatrixProducts.R002565

open OpenTanuki

/-- Over every field of characteristic zero, the product of a symmetric `2 × 2` matrix and a dense `2 × 2` matrix has border rank 6. -/
theorem main (F : Type) [Field F] [CharZero F] :
    borderRank (structuredProduct (R := F) .symmetric .dense 2 2 2) = 6 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (StructuredMatrixProducts.R002564.tensorRank_le F)) (StructuredMatrixProducts.R002564.borderRank_ge F)

end StructuredMatrixProducts.R002565
