import StructuredMatrixProducts.R002676.Main

/-! Over the field with two elements, the product of two zero-diagonal skew-symmetric `2 × 2` matrices has border rank 1, by the bounds of `StructuredMatrixProducts.R002676`. -/

namespace StructuredMatrixProducts.R002681

open OpenTanuki

/-- Over the field with two elements, the product of two zero-diagonal skew-symmetric `2 × 2` matrices has border rank 1. -/
theorem main :
    borderRank (structuredProduct (R := (ZMod 2)) .skew .skew 2 2 2) = 1 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (StructuredMatrixProducts.R002676.tensorRank_le (ZMod 2))) (StructuredMatrixProducts.R002676.borderRank_ge (ZMod 2))

end StructuredMatrixProducts.R002681
