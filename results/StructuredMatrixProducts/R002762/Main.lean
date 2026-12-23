import StructuredMatrixProducts.R002754.Main

/-! Over the field with two elements, the product of a symmetric `3 × 3` matrix and a zero-diagonal skew-symmetric `3 × 3` matrix has border rank at least 8, by the certificate of `StructuredMatrixProducts.R002754`. -/

namespace StructuredMatrixProducts.R002762

open OpenTanuki

/-- Over the field with two elements, the product of a symmetric `3 × 3` matrix and a zero-diagonal skew-symmetric `3 × 3` matrix has border rank at least 8. -/
theorem main :
    8 ≤ borderRank (structuredProduct (R := (ZMod 2)) .symmetric .skew 3 3 3) :=
  le_trans (by decide) (StructuredMatrixProducts.R002754.borderRank_ge (ZMod 2))

end StructuredMatrixProducts.R002762
