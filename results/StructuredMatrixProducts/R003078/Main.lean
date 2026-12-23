import StructuredMatrixProducts.R003064.Main

/-! Over the field with three elements, the product of two zero-diagonal skew-symmetric `4 × 4` matrices has border rank at least 16, by the certificate of `StructuredMatrixProducts.R003064`. -/

namespace StructuredMatrixProducts.R003078

open OpenTanuki

/-- Over the field with three elements, the product of two zero-diagonal skew-symmetric `4 × 4` matrices has border rank at least 16. -/
theorem main :
    16 ≤ borderRank (structuredProduct (R := (ZMod 3)) .skew .skew 4 4 4) :=
  StructuredMatrixProducts.R003064.borderRank_ge (ZMod 3) (by decide)

end StructuredMatrixProducts.R003078
