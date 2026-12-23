import StructuredMatrixProducts.R003064.Main

/-! Over every field of characteristic zero, the product of two zero-diagonal skew-symmetric `4 × 4` matrices has border rank at least 16, by the certificate of `StructuredMatrixProducts.R003064`. -/

namespace StructuredMatrixProducts.R003066

open OpenTanuki

/-- Over every field of characteristic zero, the product of two zero-diagonal skew-symmetric `4 × 4` matrices has border rank at least 16. -/
theorem main (F : Type) [Field F] [CharZero F] :
    16 ≤ borderRank (structuredProduct (R := F) .skew .skew 4 4 4) :=
  StructuredMatrixProducts.R003064.borderRank_ge F two_ne_zero

end StructuredMatrixProducts.R003066
