import StructuredMatrixProducts.R002944.Main

/-! Over the field with three elements, the product of a symmetric `4 × 4` matrix and a zero-diagonal skew-symmetric `4 × 4` matrix has tensor rank at least 17, by the certificate of `StructuredMatrixProducts.R002944`. -/

namespace StructuredMatrixProducts.R002956

open OpenTanuki

/-- Over the field with three elements, the product of a symmetric `4 × 4` matrix and a zero-diagonal skew-symmetric `4 × 4` matrix has tensor rank at least 17. -/
theorem main :
    17 ≤ tensorRank (structuredProduct (R := (ZMod 3)) .symmetric .skew 4 4 4) :=
  le_trans (by decide) ((StructuredMatrixProducts.R002944.borderRank_ge (ZMod 3)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002956
