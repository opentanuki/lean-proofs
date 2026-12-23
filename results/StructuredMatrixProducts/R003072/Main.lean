import StructuredMatrixProducts.R003070.Main

/-! Over the field with two elements, the product of two zero-diagonal skew-symmetric `4 × 4` matrices has border rank at least 15, by the certificate of `StructuredMatrixProducts.R003070`. -/

namespace StructuredMatrixProducts.R003072

open OpenTanuki

/-- Over the field with two elements, the product of two zero-diagonal skew-symmetric `4 × 4` matrices has border rank at least 15. -/
theorem main :
    15 ≤ borderRank (structuredProduct (R := (ZMod 2)) .skew .skew 4 4 4) :=
  le_trans (by decide) (StructuredMatrixProducts.R003070.borderRank_ge (ZMod 2))

end StructuredMatrixProducts.R003072
