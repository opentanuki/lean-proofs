import StructuredMatrixProducts.R002814.Main

/-! Over every field of characteristic zero, the product of an upper triangular `3 × 3` matrix and a symmetric `3 × 3` matrix has border rank at least 10, by the certificate of `StructuredMatrixProducts.R002814`. -/

namespace StructuredMatrixProducts.R002816

open OpenTanuki

/-- Over every field of characteristic zero, the product of an upper triangular `3 × 3` matrix and a symmetric `3 × 3` matrix has border rank at least 10. -/
theorem main (F : Type) [Field F] [CharZero F] :
    10 ≤ borderRank (structuredProduct (R := F) .upper .symmetric 3 3 3) :=
  le_trans (by decide) (StructuredMatrixProducts.R002814.borderRank_ge F)

end StructuredMatrixProducts.R002816
