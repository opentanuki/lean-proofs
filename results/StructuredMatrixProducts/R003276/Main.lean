import StructuredMatrixProducts.R003274.Main

/-! Over every field of characteristic zero, the product of two zero-diagonal skew-symmetric `5 × 5` matrices has border rank at least 25, by the certificate of `StructuredMatrixProducts.R003274`. -/

namespace StructuredMatrixProducts.R003276

open OpenTanuki

/-- Over every field of characteristic zero, the product of two zero-diagonal skew-symmetric `5 × 5` matrices has border rank at least 25. -/
theorem main (F : Type) [Field F] [CharZero F] :
    25 ≤ borderRank (structuredProduct (R := F) .skew .skew 5 5 5) :=
  le_trans (by decide) (StructuredMatrixProducts.R003274.borderRank_ge F)

end StructuredMatrixProducts.R003276
