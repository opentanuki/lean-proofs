import StructuredMatrixProducts.R003274.Main

/-! Over the field with three elements, the product of two zero-diagonal skew-symmetric `5 × 5` matrices has tensor rank at least 25, by the certificate of `StructuredMatrixProducts.R003274`. -/

namespace StructuredMatrixProducts.R003286

open OpenTanuki

/-- Over the field with three elements, the product of two zero-diagonal skew-symmetric `5 × 5` matrices has tensor rank at least 25. -/
theorem main :
    25 ≤ tensorRank (structuredProduct (R := (ZMod 3)) .skew .skew 5 5 5) :=
  le_trans (by decide) ((StructuredMatrixProducts.R003274.borderRank_ge (ZMod 3)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R003286
