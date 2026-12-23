import StructuredMatrixProducts.R002944.Main

/-! Over the field with two elements, the product of a symmetric `4 × 4` matrix and a zero-diagonal skew-symmetric `4 × 4` matrix has border rank at least 16, by the certificate of `StructuredMatrixProducts.R002944`. -/

namespace StructuredMatrixProducts.R002952

open OpenTanuki

/-- Over the field with two elements, the product of a symmetric `4 × 4` matrix and a zero-diagonal skew-symmetric `4 × 4` matrix has border rank at least 16. -/
theorem main :
    16 ≤ borderRank (structuredProduct (R := (ZMod 2)) .symmetric .skew 4 4 4) :=
  le_trans (by decide) (StructuredMatrixProducts.R002944.borderRank_ge (ZMod 2))

end StructuredMatrixProducts.R002952
