import StructuredMatrixProducts.R002832.Main

/-! Over the field with three elements, the product of an upper triangular `3 × 3` matrix and a zero-diagonal skew-symmetric `3 × 3` matrix has border rank at least 9, by the certificate of `StructuredMatrixProducts.R002832`. -/

namespace StructuredMatrixProducts.R002846

open OpenTanuki

/-- Over the field with three elements, the product of an upper triangular `3 × 3` matrix and a zero-diagonal skew-symmetric `3 × 3` matrix has border rank at least 9. -/
theorem main :
    9 ≤ borderRank (structuredProduct (R := (ZMod 3)) .upper .skew 3 3 3) :=
  le_trans (by decide) (StructuredMatrixProducts.R002832.borderRank_ge (ZMod 3))

end StructuredMatrixProducts.R002846
