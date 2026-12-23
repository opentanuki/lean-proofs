import StructuredMatrixProducts.R002592.Main

/-! Over the field with three elements, the product of a symmetric `2 × 2` matrix and a zero-diagonal skew-symmetric `2 × 2` matrix has border rank 3, by the bounds of `StructuredMatrixProducts.R002592`. -/

namespace StructuredMatrixProducts.R002601

open OpenTanuki

/-- Over the field with three elements, the product of a symmetric `2 × 2` matrix and a zero-diagonal skew-symmetric `2 × 2` matrix has border rank 3. -/
theorem main :
    borderRank (structuredProduct (R := (ZMod 3)) .symmetric .skew 2 2 2) = 3 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (StructuredMatrixProducts.R002592.tensorRank_le (ZMod 3))) (StructuredMatrixProducts.R002592.borderRank_ge (ZMod 3))

end StructuredMatrixProducts.R002601
