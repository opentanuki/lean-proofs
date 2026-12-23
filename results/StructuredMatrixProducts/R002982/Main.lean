import StructuredMatrixProducts.R002980.Main

/-! Over every field of characteristic zero, the product of an upper triangular `4 × 4` matrix and a diagonal-plus-skew `4 × 4` matrix has border rank at least 17, by the certificate of `StructuredMatrixProducts.R002980`. -/

namespace StructuredMatrixProducts.R002982

open OpenTanuki

/-- Over every field of characteristic zero, the product of an upper triangular `4 × 4` matrix and a diagonal-plus-skew `4 × 4` matrix has border rank at least 17. -/
theorem main (F : Type) [Field F] [CharZero F] :
    17 ≤ borderRank (structuredProduct (R := F) .upper .diagSkew 4 4 4) :=
  le_trans (by decide) (StructuredMatrixProducts.R002980.borderRank_ge F)

end StructuredMatrixProducts.R002982
