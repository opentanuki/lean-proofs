import StructuredMatrixProducts.R002652.Main

/-! Over the field with two elements, the product of an upper triangular `2 × 2` matrix and a zero-diagonal skew-symmetric `2 × 2` matrix has tensor rank 3, by the bounds of `StructuredMatrixProducts.R002652`. -/

namespace StructuredMatrixProducts.R002656

open OpenTanuki

/-- Over the field with two elements, the product of an upper triangular `2 × 2` matrix and a zero-diagonal skew-symmetric `2 × 2` matrix has tensor rank 3. -/
theorem main :
    tensorRank (structuredProduct (R := (ZMod 2)) .upper .skew 2 2 2) = 3 :=
  le_antisymm (StructuredMatrixProducts.R002652.tensorRank_le (ZMod 2)) ((StructuredMatrixProducts.R002652.borderRank_ge (ZMod 2)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002656
