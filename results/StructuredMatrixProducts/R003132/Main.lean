import StructuredMatrixProducts.R003124.Main

/-! Over the field with three elements, the product of a symmetric `5 × 5` matrix and a diagonal-plus-skew `5 × 5` matrix has border rank at least 25, by the certificate of `StructuredMatrixProducts.R003124`. -/

namespace StructuredMatrixProducts.R003132

open OpenTanuki

/-- Over the field with three elements, the product of a symmetric `5 × 5` matrix and a diagonal-plus-skew `5 × 5` matrix has border rank at least 25. -/
theorem main :
    25 ≤ borderRank (structuredProduct (R := (ZMod 3)) .symmetric .diagSkew 5 5 5) :=
  le_trans (by decide) (StructuredMatrixProducts.R003124.borderRank_ge (ZMod 3))

end StructuredMatrixProducts.R003132
