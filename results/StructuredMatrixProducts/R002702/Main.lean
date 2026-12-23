import StructuredMatrixProducts.R002700.Main

/-! Over every field of characteristic zero, the product of two diagonal-plus-skew `3 × 3` matrices has border rank at least 10, by the certificate of `StructuredMatrixProducts.R002700`. -/

namespace StructuredMatrixProducts.R002702

open OpenTanuki

/-- Over every field of characteristic zero, the product of two diagonal-plus-skew `3 × 3` matrices has border rank at least 10. -/
theorem main (F : Type) [Field F] [CharZero F] :
    10 ≤ borderRank (structuredProduct (R := F) .diagSkew .diagSkew 3 3 3) :=
  le_trans (by decide) (StructuredMatrixProducts.R002700.borderRank_ge F)

end StructuredMatrixProducts.R002702
