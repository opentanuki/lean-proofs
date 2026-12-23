import StructuredMatrixProducts.R003052.Main

/-! Over the field with three elements, the product of a zero-diagonal skew-symmetric `4 × 4` matrix and a dense `4 × 4` matrix has tensor rank at least 24, by the certificate of `StructuredMatrixProducts.R003052`. -/

namespace StructuredMatrixProducts.R003058

open OpenTanuki

/-- Over the field with three elements, the product of a zero-diagonal skew-symmetric `4 × 4` matrix and a dense `4 × 4` matrix has tensor rank at least 24. -/
theorem main :
    24 ≤ tensorRank (structuredProduct (R := (ZMod 3)) .skew .dense 4 4 4) :=
  le_trans (by decide) ((StructuredMatrixProducts.R003052.borderRank_ge (ZMod 3)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R003058
