import StructuredMatrixProducts.R002640.Main

/-! Over the field with two elements, the product of an upper triangular `2 × 2` matrix and a symmetric `2 × 2` matrix has tensor rank 5, by the bounds of `StructuredMatrixProducts.R002640`. -/

namespace StructuredMatrixProducts.R002644

open OpenTanuki

/-- Over the field with two elements, the product of an upper triangular `2 × 2` matrix and a symmetric `2 × 2` matrix has tensor rank 5. -/
theorem main :
    tensorRank (structuredProduct (R := (ZMod 2)) .upper .symmetric 2 2 2) = 5 :=
  le_antisymm (StructuredMatrixProducts.R002640.tensorRank_le (ZMod 2)) ((StructuredMatrixProducts.R002640.borderRank_ge (ZMod 2)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002644
