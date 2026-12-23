import StructuredMatrixProducts.R002564.Main

/-! Over the field with three elements, the product of a symmetric `2 × 2` matrix and a dense `2 × 2` matrix has tensor rank 6, by the bounds of `StructuredMatrixProducts.R002564`. -/

namespace StructuredMatrixProducts.R002574

open OpenTanuki

/-- Over the field with three elements, the product of a symmetric `2 × 2` matrix and a dense `2 × 2` matrix has tensor rank 6. -/
theorem main :
    tensorRank (structuredProduct (R := (ZMod 3)) .symmetric .dense 2 2 2) = 6 :=
  le_antisymm (StructuredMatrixProducts.R002564.tensorRank_le (ZMod 3)) ((StructuredMatrixProducts.R002564.borderRank_ge (ZMod 3)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002574
