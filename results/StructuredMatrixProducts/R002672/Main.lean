import StructuredMatrixProducts.R002664.Main

/-! Over the field with three elements, the product of a zero-diagonal skew-symmetric `2 × 2` matrix and a dense `2 × 2` matrix has tensor rank 4, by the bounds of `StructuredMatrixProducts.R002664`. -/

namespace StructuredMatrixProducts.R002672

open OpenTanuki

/-- Over the field with three elements, the product of a zero-diagonal skew-symmetric `2 × 2` matrix and a dense `2 × 2` matrix has tensor rank 4. -/
theorem main :
    tensorRank (structuredProduct (R := (ZMod 3)) .skew .dense 2 2 2) = 4 :=
  le_antisymm (StructuredMatrixProducts.R002664.tensorRank_le (ZMod 3)) ((StructuredMatrixProducts.R002664.borderRank_ge (ZMod 3)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002672
