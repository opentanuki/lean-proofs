import StructuredMatrixProducts.R002582.Main

/-! Over the field with two elements, the product of two symmetric `2 × 2` matrices has border rank at least 5, by the certificate of `StructuredMatrixProducts.R002582`. -/

namespace StructuredMatrixProducts.R002584

open OpenTanuki

/-- Over the field with two elements, the product of two symmetric `2 × 2` matrices has border rank at least 5. -/
theorem main :
    5 ≤ borderRank (structuredProduct (R := (ZMod 2)) .symmetric .symmetric 2 2 2) :=
  le_trans (by decide) (StructuredMatrixProducts.R002582.borderRank_ge (ZMod 2))

end StructuredMatrixProducts.R002584
