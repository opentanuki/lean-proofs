import StructuredMatrixProducts.R002884.Main

/-! Over the field with three elements, the product of two diagonal-plus-skew `4 × 4` matrices has border rank at least 17, by the certificate of `StructuredMatrixProducts.R002884`. -/

namespace StructuredMatrixProducts.R002892

open OpenTanuki

/-- Over the field with three elements, the product of two diagonal-plus-skew `4 × 4` matrices has border rank at least 17. -/
theorem main :
    17 ≤ borderRank (structuredProduct (R := (ZMod 3)) .diagSkew .diagSkew 4 4 4) :=
  le_trans (by decide) (StructuredMatrixProducts.R002884.borderRank_ge (ZMod 3))

end StructuredMatrixProducts.R002892
