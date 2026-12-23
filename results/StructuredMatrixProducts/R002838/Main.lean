import StructuredMatrixProducts.R002832.Main

/-! Over the field with two elements, the product of an upper triangular `3 × 3` matrix and a zero-diagonal skew-symmetric `3 × 3` matrix has tensor rank at least 8, by the certificate of `StructuredMatrixProducts.R002832`. -/

namespace StructuredMatrixProducts.R002838

open OpenTanuki

/-- Over the field with two elements, the product of an upper triangular `3 × 3` matrix and a zero-diagonal skew-symmetric `3 × 3` matrix has tensor rank at least 8. -/
theorem main :
    8 ≤ tensorRank (structuredProduct (R := (ZMod 2)) .upper .skew 3 3 3) :=
  le_trans (by decide) ((StructuredMatrixProducts.R002832.borderRank_ge (ZMod 2)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002838
