import StructuredMatrixProducts.R003274.Main

/-! Over the field with three elements, the product of two zero-diagonal skew-symmetric `5 × 5` matrices has border rank at least 25, by the certificate of `StructuredMatrixProducts.R003274`. -/

namespace StructuredMatrixProducts.R003288

open OpenTanuki

/-- Over the field with three elements, the product of two zero-diagonal skew-symmetric `5 × 5` matrices has border rank at least 25. -/
theorem main :
    25 ≤ borderRank (structuredProduct (R := (ZMod 3)) .skew .skew 5 5 5) :=
  le_trans (by decide) (StructuredMatrixProducts.R003274.borderRank_ge (ZMod 3))

end StructuredMatrixProducts.R003288
