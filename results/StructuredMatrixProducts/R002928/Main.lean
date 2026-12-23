import StructuredMatrixProducts.R002926.Main

/-! Over every field of characteristic zero, the product of two symmetric `4 × 4` matrices has border rank at least 17, by the certificate of `StructuredMatrixProducts.R002926`. -/

namespace StructuredMatrixProducts.R002928

open OpenTanuki

/-- Over every field of characteristic zero, the product of two symmetric `4 × 4` matrices has border rank at least 17. -/
theorem main (F : Type) [Field F] [CharZero F] :
    17 ≤ borderRank (structuredProduct (R := F) .symmetric .symmetric 4 4 4) :=
  le_trans (by decide) (StructuredMatrixProducts.R002926.borderRank_ge F)

end StructuredMatrixProducts.R002928
