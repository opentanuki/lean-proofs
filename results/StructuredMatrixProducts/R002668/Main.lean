import StructuredMatrixProducts.R002664.Main

/-! Over the field with two elements, the product of a zero-diagonal skew-symmetric `2 × 2` matrix and a dense `2 × 2` matrix has tensor rank 4, by the bounds of `StructuredMatrixProducts.R002664`. -/

namespace StructuredMatrixProducts.R002668

open OpenTanuki

/-- Over the field with two elements, the product of a zero-diagonal skew-symmetric `2 × 2` matrix and a dense `2 × 2` matrix has tensor rank 4. -/
theorem main :
    tensorRank (structuredProduct (R := (ZMod 2)) .skew .dense 2 2 2) = 4 :=
  le_antisymm (StructuredMatrixProducts.R002664.tensorRank_le (ZMod 2)) ((StructuredMatrixProducts.R002664.borderRank_ge (ZMod 2)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002668
