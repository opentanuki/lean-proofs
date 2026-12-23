import StructuredMatrixProducts.R002860.Main

/-! Over the field with three elements, the product of two zero-diagonal skew-symmetric `3 × 3` matrices has border rank 9, by the bounds of `StructuredMatrixProducts.R002860`. -/

namespace StructuredMatrixProducts.R002869

open OpenTanuki

/-- Over the field with three elements, the product of two zero-diagonal skew-symmetric `3 × 3` matrices has border rank 9. -/
theorem main :
    borderRank (structuredProduct (R := (ZMod 3)) .skew .skew 3 3 3) = 9 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (StructuredMatrixProducts.R002860.tensorRank_le (ZMod 3))) (StructuredMatrixProducts.R002860.borderRank_ge (ZMod 3) (by decide))

end StructuredMatrixProducts.R002869
