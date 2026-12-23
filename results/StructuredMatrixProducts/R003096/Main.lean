import StructuredMatrixProducts.R003094.Main

/-! Over every field of characteristic zero, the product of two diagonal-plus-skew `5 × 5` matrices has border rank at least 25, by the certificate of `StructuredMatrixProducts.R003094`. -/

namespace StructuredMatrixProducts.R003096

open OpenTanuki

/-- Over every field of characteristic zero, the product of two diagonal-plus-skew `5 × 5` matrices has border rank at least 25. -/
theorem main (F : Type) [Field F] [CharZero F] :
    25 ≤ borderRank (structuredProduct (R := F) .diagSkew .diagSkew 5 5 5) :=
  le_trans (by decide) (StructuredMatrixProducts.R003094.borderRank_ge F)

end StructuredMatrixProducts.R003096
