import StructuredMatrixProducts.R003136.Main

/-! Over every field of characteristic zero, the product of two symmetric `5 × 5` matrices has border rank at least 25, by the certificate of `StructuredMatrixProducts.R003136`. -/

namespace StructuredMatrixProducts.R003138

open OpenTanuki

/-- Over every field of characteristic zero, the product of two symmetric `5 × 5` matrices has border rank at least 25. -/
theorem main (F : Type) [Field F] [CharZero F] :
    25 ≤ borderRank (structuredProduct (R := F) .symmetric .symmetric 5 5 5) :=
  le_trans (by decide) (StructuredMatrixProducts.R003136.borderRank_ge F)

end StructuredMatrixProducts.R003138
