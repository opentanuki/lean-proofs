import StructuredMatrixProducts.R002564.Main

/-! Over the field with three elements, the product of a symmetric `2 × 2` matrix and a dense `2 × 2` matrix has border rank 6, by the bounds of `StructuredMatrixProducts.R002564`. -/

namespace StructuredMatrixProducts.R002575

open OpenTanuki

/-- Over the field with three elements, the product of a symmetric `2 × 2` matrix and a dense `2 × 2` matrix has border rank 6. -/
theorem main :
    borderRank (structuredProduct (R := (ZMod 3)) .symmetric .dense 2 2 2) = 6 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (StructuredMatrixProducts.R002564.tensorRank_le (ZMod 3))) (StructuredMatrixProducts.R002564.borderRank_ge (ZMod 3))

end StructuredMatrixProducts.R002575
