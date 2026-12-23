import StructuredMatrixProducts.R002914.Main

/-! Over the field with three elements, the product of a symmetric `4 × 4` matrix and a diagonal-plus-skew `4 × 4` matrix has border rank at least 17, by the certificate of `StructuredMatrixProducts.R002914`. -/

namespace StructuredMatrixProducts.R002922

open OpenTanuki

/-- Over the field with three elements, the product of a symmetric `4 × 4` matrix and a diagonal-plus-skew `4 × 4` matrix has border rank at least 17. -/
theorem main :
    17 ≤ borderRank (structuredProduct (R := (ZMod 3)) .symmetric .diagSkew 4 4 4) :=
  le_trans (by decide) (StructuredMatrixProducts.R002914.borderRank_ge (ZMod 3))

end StructuredMatrixProducts.R002922
