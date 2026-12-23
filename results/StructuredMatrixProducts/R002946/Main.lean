import StructuredMatrixProducts.R002944.Main

/-! Over every field of characteristic zero, the product of a symmetric `4 × 4` matrix and a zero-diagonal skew-symmetric `4 × 4` matrix has border rank at least 17, by the certificate of `StructuredMatrixProducts.R002944`. -/

namespace StructuredMatrixProducts.R002946

open OpenTanuki

/-- Over every field of characteristic zero, the product of a symmetric `4 × 4` matrix and a zero-diagonal skew-symmetric `4 × 4` matrix has border rank at least 17. -/
theorem main (F : Type) [Field F] [CharZero F] :
    17 ≤ borderRank (structuredProduct (R := F) .symmetric .skew 4 4 4) :=
  le_trans (by decide) (StructuredMatrixProducts.R002944.borderRank_ge F)

end StructuredMatrixProducts.R002946
