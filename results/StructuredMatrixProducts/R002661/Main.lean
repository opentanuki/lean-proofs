import StructuredMatrixProducts.R002652.Main

/-! Over the field with three elements, the product of an upper triangular `2 × 2` matrix and a zero-diagonal skew-symmetric `2 × 2` matrix has border rank 3, by the bounds of `StructuredMatrixProducts.R002652`. -/

namespace StructuredMatrixProducts.R002661

open OpenTanuki

/-- Over the field with three elements, the product of an upper triangular `2 × 2` matrix and a zero-diagonal skew-symmetric `2 × 2` matrix has border rank 3. -/
theorem main :
    borderRank (structuredProduct (R := (ZMod 3)) .upper .skew 2 2 2) = 3 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (StructuredMatrixProducts.R002652.tensorRank_le (ZMod 3))) (StructuredMatrixProducts.R002652.borderRank_ge (ZMod 3))

end StructuredMatrixProducts.R002661
