import StructuredMatrixProducts.R002676.Main

/-! Over the field with two elements, the product of two zero-diagonal skew-symmetric `2 × 2` matrices has tensor rank 1, by the bounds of `StructuredMatrixProducts.R002676`. -/

namespace StructuredMatrixProducts.R002680

open OpenTanuki

/-- Over the field with two elements, the product of two zero-diagonal skew-symmetric `2 × 2` matrices has tensor rank 1. -/
theorem main :
    tensorRank (structuredProduct (R := (ZMod 2)) .skew .skew 2 2 2) = 1 :=
  le_antisymm (StructuredMatrixProducts.R002676.tensorRank_le (ZMod 2)) ((StructuredMatrixProducts.R002676.borderRank_ge (ZMod 2)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002680
