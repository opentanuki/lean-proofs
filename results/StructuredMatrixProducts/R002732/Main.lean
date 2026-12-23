import StructuredMatrixProducts.R002730.Main

/-! Over every field of characteristic zero, the product of a symmetric `3 × 3` matrix and a diagonal-plus-skew `3 × 3` matrix has border rank at least 10, by the certificate of `StructuredMatrixProducts.R002730`. -/

namespace StructuredMatrixProducts.R002732

open OpenTanuki

/-- Over every field of characteristic zero, the product of a symmetric `3 × 3` matrix and a diagonal-plus-skew `3 × 3` matrix has border rank at least 10. -/
theorem main (F : Type) [Field F] [CharZero F] :
    10 ≤ borderRank (structuredProduct (R := F) .symmetric .diagSkew 3 3 3) :=
  le_trans (by decide) (StructuredMatrixProducts.R002730.borderRank_ge F)

end StructuredMatrixProducts.R002732
