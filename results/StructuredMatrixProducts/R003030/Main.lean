import StructuredMatrixProducts.R003028.Main

/-! Over every field of characteristic zero, the product of an upper triangular `4 × 4` matrix and a zero-diagonal skew-symmetric `4 × 4` matrix has border rank at least 17, by the certificate of `StructuredMatrixProducts.R003028`. -/

namespace StructuredMatrixProducts.R003030

open OpenTanuki

/-- Over every field of characteristic zero, the product of an upper triangular `4 × 4` matrix and a zero-diagonal skew-symmetric `4 × 4` matrix has border rank at least 17. -/
theorem main (F : Type) [Field F] [CharZero F] :
    17 ≤ borderRank (structuredProduct (R := F) .upper .skew 4 4 4) :=
  le_trans (by decide) (StructuredMatrixProducts.R003028.borderRank_ge F)

end StructuredMatrixProducts.R003030
