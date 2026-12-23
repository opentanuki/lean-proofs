import StructuredMatrixProducts.R002700.Main

/-! Over the field with three elements, the product of two diagonal-plus-skew `3 × 3` matrices has border rank at least 10, by the certificate of `StructuredMatrixProducts.R002700`. -/

namespace StructuredMatrixProducts.R002708

open OpenTanuki

/-- Over the field with three elements, the product of two diagonal-plus-skew `3 × 3` matrices has border rank at least 10. -/
theorem main :
    10 ≤ borderRank (structuredProduct (R := (ZMod 3)) .diagSkew .diagSkew 3 3 3) :=
  le_trans (by decide) (StructuredMatrixProducts.R002700.borderRank_ge (ZMod 3))

end StructuredMatrixProducts.R002708
