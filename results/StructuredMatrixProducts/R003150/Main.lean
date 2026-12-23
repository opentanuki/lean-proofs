import StructuredMatrixProducts.R003136.Main

/-! Over the field with three elements, the product of two symmetric `5 × 5` matrices has border rank at least 25, by the certificate of `StructuredMatrixProducts.R003136`. -/

namespace StructuredMatrixProducts.R003150

open OpenTanuki

/-- Over the field with three elements, the product of two symmetric `5 × 5` matrices has border rank at least 25. -/
theorem main :
    25 ≤ borderRank (structuredProduct (R := (ZMod 3)) .symmetric .symmetric 5 5 5) :=
  le_trans (by decide) (StructuredMatrixProducts.R003136.borderRank_ge (ZMod 3))

end StructuredMatrixProducts.R003150
