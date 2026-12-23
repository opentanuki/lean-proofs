import StructuredMatrixProducts.R002640.Main

/-! Over the field with three elements, the product of an upper triangular `2 × 2` matrix and a symmetric `2 × 2` matrix has border rank 5, by the bounds of `StructuredMatrixProducts.R002640`. -/

namespace StructuredMatrixProducts.R002649

open OpenTanuki

/-- Over the field with three elements, the product of an upper triangular `2 × 2` matrix and a symmetric `2 × 2` matrix has border rank 5. -/
theorem main :
    borderRank (structuredProduct (R := (ZMod 3)) .upper .symmetric 2 2 2) = 5 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (StructuredMatrixProducts.R002640.tensorRank_le (ZMod 3))) (StructuredMatrixProducts.R002640.borderRank_ge (ZMod 3))

end StructuredMatrixProducts.R002649
