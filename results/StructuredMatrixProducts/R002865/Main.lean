import StructuredMatrixProducts.R002864.Main

/-! Over the field with two elements, the product of two zero-diagonal skew-symmetric `3 × 3` matrices has border rank 8, by the bounds of
`StructuredMatrixProducts.R002864`. -/

namespace StructuredMatrixProducts.R002865

open OpenTanuki

/-- Over the field with two elements, the product of two zero-diagonal skew-symmetric `3 × 3` matrices has border rank 8. -/
theorem main : borderRank (structuredProduct (R := (ZMod 2)) .skew .skew 3 3 3) = 8 :=
  le_antisymm ((borderRank_le_tensorRank _).trans StructuredMatrixProducts.R002864.tensorRank_le_eight)
    (StructuredMatrixProducts.R002864.borderRank_ge (ZMod 2))

end StructuredMatrixProducts.R002865
