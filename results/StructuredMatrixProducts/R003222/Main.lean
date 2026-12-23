import StructuredMatrixProducts.R003220.Main

/-! Over every field of characteristic zero, the product of an upper triangular `5 × 5` matrix and a symmetric `5 × 5` matrix has border rank at least 25, by the certificate of `StructuredMatrixProducts.R003220`. -/

namespace StructuredMatrixProducts.R003222

open OpenTanuki

/-- Over every field of characteristic zero, the product of an upper triangular `5 × 5` matrix and a symmetric `5 × 5` matrix has border rank at least 25. -/
theorem main (F : Type) [Field F] [CharZero F] :
    25 ≤ borderRank (structuredProduct (R := F) .upper .symmetric 5 5 5) :=
  le_trans (by decide) (StructuredMatrixProducts.R003220.borderRank_ge F)

end StructuredMatrixProducts.R003222
