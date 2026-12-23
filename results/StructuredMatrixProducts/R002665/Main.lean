import StructuredMatrixProducts.R002664.Main

/-! Over every field of characteristic zero, the product of a zero-diagonal skew-symmetric `2 × 2` matrix and a dense `2 × 2` matrix has border rank 4, by the bounds of `StructuredMatrixProducts.R002664`. -/

namespace StructuredMatrixProducts.R002665

open OpenTanuki

/-- Over every field of characteristic zero, the product of a zero-diagonal skew-symmetric `2 × 2` matrix and a dense `2 × 2` matrix has border rank 4. -/
theorem main (F : Type) [Field F] [CharZero F] :
    borderRank (structuredProduct (R := F) .skew .dense 2 2 2) = 4 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (StructuredMatrixProducts.R002664.tensorRank_le F)) (StructuredMatrixProducts.R002664.borderRank_ge F)

end StructuredMatrixProducts.R002665
