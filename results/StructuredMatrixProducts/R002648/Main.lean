import StructuredMatrixProducts.R002640.Main

/-! Over the field with three elements, the product of an upper triangular `2 × 2` matrix and a symmetric `2 × 2` matrix has tensor rank 5, by the bounds of `StructuredMatrixProducts.R002640`. -/

namespace StructuredMatrixProducts.R002648

open OpenTanuki

/-- Over the field with three elements, the product of an upper triangular `2 × 2` matrix and a symmetric `2 × 2` matrix has tensor rank 5. -/
theorem main :
    tensorRank (structuredProduct (R := (ZMod 3)) .upper .symmetric 2 2 2) = 5 :=
  le_antisymm (StructuredMatrixProducts.R002640.tensorRank_le (ZMod 3)) ((StructuredMatrixProducts.R002640.borderRank_ge (ZMod 3)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002648
