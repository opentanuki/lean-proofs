import StructuredMatrixProducts.R002944.Main

/-! Over the field with three elements, the product of a symmetric `4 × 4` matrix and a zero-diagonal skew-symmetric `4 × 4` matrix has border rank at least 17, by the certificate of `StructuredMatrixProducts.R002944`. -/

namespace StructuredMatrixProducts.R002958

open OpenTanuki

/-- Over the field with three elements, the product of a symmetric `4 × 4` matrix and a zero-diagonal skew-symmetric `4 × 4` matrix has border rank at least 17. -/
theorem main :
    17 ≤ borderRank (structuredProduct (R := (ZMod 3)) .symmetric .skew 4 4 4) :=
  le_trans (by decide) (StructuredMatrixProducts.R002944.borderRank_ge (ZMod 3))

end StructuredMatrixProducts.R002958
