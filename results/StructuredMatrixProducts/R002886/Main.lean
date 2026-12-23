import StructuredMatrixProducts.R002884.Main

/-! Over every field of characteristic zero, the product of two diagonal-plus-skew `4 × 4` matrices has border rank at least 17, by the certificate of `StructuredMatrixProducts.R002884`. -/

namespace StructuredMatrixProducts.R002886

open OpenTanuki

/-- Over every field of characteristic zero, the product of two diagonal-plus-skew `4 × 4` matrices has border rank at least 17. -/
theorem main (F : Type) [Field F] [CharZero F] :
    17 ≤ borderRank (structuredProduct (R := F) .diagSkew .diagSkew 4 4 4) :=
  le_trans (by decide) (StructuredMatrixProducts.R002884.borderRank_ge F)

end StructuredMatrixProducts.R002886
