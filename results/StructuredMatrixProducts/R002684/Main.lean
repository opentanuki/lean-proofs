import StructuredMatrixProducts.R002676.Main

/-! Over the field with three elements, the product of two zero-diagonal skew-symmetric `2 × 2` matrices has tensor rank 1, by the bounds of `StructuredMatrixProducts.R002676`. -/

namespace StructuredMatrixProducts.R002684

open OpenTanuki

/-- Over the field with three elements, the product of two zero-diagonal skew-symmetric `2 × 2` matrices has tensor rank 1. -/
theorem main :
    tensorRank (structuredProduct (R := (ZMod 3)) .skew .skew 2 2 2) = 1 :=
  le_antisymm (StructuredMatrixProducts.R002676.tensorRank_le (ZMod 3)) ((StructuredMatrixProducts.R002676.borderRank_ge (ZMod 3)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002684
