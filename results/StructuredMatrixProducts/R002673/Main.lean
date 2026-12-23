import StructuredMatrixProducts.R002664.Main

/-! Over the field with three elements, the product of a zero-diagonal skew-symmetric `2 × 2` matrix and a dense `2 × 2` matrix has border rank 4, by the bounds of `StructuredMatrixProducts.R002664`. -/

namespace StructuredMatrixProducts.R002673

open OpenTanuki

/-- Over the field with three elements, the product of a zero-diagonal skew-symmetric `2 × 2` matrix and a dense `2 × 2` matrix has border rank 4. -/
theorem main :
    borderRank (structuredProduct (R := (ZMod 3)) .skew .dense 2 2 2) = 4 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (StructuredMatrixProducts.R002664.tensorRank_le (ZMod 3))) (StructuredMatrixProducts.R002664.borderRank_ge (ZMod 3))

end StructuredMatrixProducts.R002673
