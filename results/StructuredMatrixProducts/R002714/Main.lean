import StructuredMatrixProducts.R002712.Main

/-! Over every field of characteristic zero, the product of a symmetric `3 × 3` matrix and a dense `3 × 3` matrix has border rank at least 15, by the certificate of `StructuredMatrixProducts.R002712`. -/

namespace StructuredMatrixProducts.R002714

open OpenTanuki

/-- Over every field of characteristic zero, the product of a symmetric `3 × 3` matrix and a dense `3 × 3` matrix has border rank at least 15. -/
theorem main (F : Type) [Field F] [CharZero F] :
    15 ≤ borderRank (structuredProduct (R := F) .symmetric .dense 3 3 3) :=
  le_trans (by decide) (StructuredMatrixProducts.R002712.borderRank_ge F)

end StructuredMatrixProducts.R002714
