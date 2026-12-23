import StructuredMatrixProducts.R002860.Main

/-! Over the field with three elements, the product of two zero-diagonal skew-symmetric `3 × 3` matrices has tensor rank 9, by the bounds of `StructuredMatrixProducts.R002860`. -/

namespace StructuredMatrixProducts.R002868

open OpenTanuki

/-- Over the field with three elements, the product of two zero-diagonal skew-symmetric `3 × 3` matrices has tensor rank 9. -/
theorem main :
    tensorRank (structuredProduct (R := (ZMod 3)) .skew .skew 3 3 3) = 9 :=
  le_antisymm (StructuredMatrixProducts.R002860.tensorRank_le (ZMod 3)) ((StructuredMatrixProducts.R002860.borderRank_ge (ZMod 3) (by decide)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002868
