import StructuredMatrixProducts.R002832.Main

/-! Over every field of characteristic zero, the product of an upper triangular `3 × 3` matrix and a zero-diagonal skew-symmetric `3 × 3` matrix has border rank at least 9, by the certificate of `StructuredMatrixProducts.R002832`. -/

namespace StructuredMatrixProducts.R002834

open OpenTanuki

/-- Over every field of characteristic zero, the product of an upper triangular `3 × 3` matrix and a zero-diagonal skew-symmetric `3 × 3` matrix has border rank at least 9. -/
theorem main (F : Type) [Field F] [CharZero F] :
    9 ≤ borderRank (structuredProduct (R := F) .upper .skew 3 3 3) :=
  le_trans (by decide) (StructuredMatrixProducts.R002832.borderRank_ge F)

end StructuredMatrixProducts.R002834
