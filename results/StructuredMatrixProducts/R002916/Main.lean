import StructuredMatrixProducts.R002914.Main

/-! Over every field of characteristic zero, the product of a symmetric `4 × 4` matrix and a diagonal-plus-skew `4 × 4` matrix has border rank at least 17, by the certificate of `StructuredMatrixProducts.R002914`. -/

namespace StructuredMatrixProducts.R002916

open OpenTanuki

/-- Over every field of characteristic zero, the product of a symmetric `4 × 4` matrix and a diagonal-plus-skew `4 × 4` matrix has border rank at least 17. -/
theorem main (F : Type) [Field F] [CharZero F] :
    17 ≤ borderRank (structuredProduct (R := F) .symmetric .diagSkew 4 4 4) :=
  le_trans (by decide) (StructuredMatrixProducts.R002914.borderRank_ge F)

end StructuredMatrixProducts.R002916
