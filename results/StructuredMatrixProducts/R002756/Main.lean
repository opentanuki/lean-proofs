import StructuredMatrixProducts.R002754.Main

/-! Over every field of characteristic zero, the product of a symmetric `3 × 3` matrix and a zero-diagonal skew-symmetric `3 × 3` matrix has border rank at least 9, by the certificate of `StructuredMatrixProducts.R002754`. -/

namespace StructuredMatrixProducts.R002756

open OpenTanuki

/-- Over every field of characteristic zero, the product of a symmetric `3 × 3` matrix and a zero-diagonal skew-symmetric `3 × 3` matrix has border rank at least 9. -/
theorem main (F : Type) [Field F] [CharZero F] :
    9 ≤ borderRank (structuredProduct (R := F) .symmetric .skew 3 3 3) :=
  le_trans (by decide) (StructuredMatrixProducts.R002754.borderRank_ge F)

end StructuredMatrixProducts.R002756
