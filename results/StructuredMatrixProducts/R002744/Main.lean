import StructuredMatrixProducts.R002742.Main

/-! Over every field of characteristic zero, the product of two symmetric `3 × 3` matrices has border rank at least 10, by the certificate of `StructuredMatrixProducts.R002742`. -/

namespace StructuredMatrixProducts.R002744

open OpenTanuki

/-- Over every field of characteristic zero, the product of two symmetric `3 × 3` matrices has border rank at least 10. -/
theorem main (F : Type) [Field F] [CharZero F] :
    10 ≤ borderRank (structuredProduct (R := F) .symmetric .symmetric 3 3 3) :=
  le_trans (by decide) (StructuredMatrixProducts.R002742.borderRank_ge F)

end StructuredMatrixProducts.R002744
