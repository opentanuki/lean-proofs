import StructuredMatrixProducts.R003028.Main

/-! Over the field with two elements, the product of an upper triangular `4 × 4` matrix and a zero-diagonal skew-symmetric `4 × 4` matrix has border rank at least 16, by the certificate of `StructuredMatrixProducts.R003028`. -/

namespace StructuredMatrixProducts.R003036

open OpenTanuki

/-- Over the field with two elements, the product of an upper triangular `4 × 4` matrix and a zero-diagonal skew-symmetric `4 × 4` matrix has border rank at least 16. -/
theorem main :
    16 ≤ borderRank (structuredProduct (R := (ZMod 2)) .upper .skew 4 4 4) :=
  le_trans (by decide) (StructuredMatrixProducts.R003028.borderRank_ge (ZMod 2))

end StructuredMatrixProducts.R003036
