import StructuredMatrixProducts.R002790.Main

/-! Over every field of characteristic zero, the product of an upper triangular `3 × 3` matrix and a diagonal-plus-skew `3 × 3` matrix has border rank at least 10, by the certificate of `StructuredMatrixProducts.R002790`. -/

namespace StructuredMatrixProducts.R002792

open OpenTanuki

/-- Over every field of characteristic zero, the product of an upper triangular `3 × 3` matrix and a diagonal-plus-skew `3 × 3` matrix has border rank at least 10. -/
theorem main (F : Type) [Field F] [CharZero F] :
    10 ≤ borderRank (structuredProduct (R := F) .upper .diagSkew 3 3 3) :=
  le_trans (by decide) (StructuredMatrixProducts.R002790.borderRank_ge F)

end StructuredMatrixProducts.R002792
