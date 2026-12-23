import StructuredMatrixProducts.R003052.Main

/-! Over the field with two elements, the product of a zero-diagonal skew-symmetric `4 × 4` matrix and a dense `4 × 4` matrix has border rank at least 24, by the certificate of `StructuredMatrixProducts.R003052`. -/

namespace StructuredMatrixProducts.R003054

open OpenTanuki

/-- Over the field with two elements, the product of a zero-diagonal skew-symmetric `4 × 4` matrix and a dense `4 × 4` matrix has border rank at least 24. -/
theorem main :
    24 ≤ borderRank (structuredProduct (R := (ZMod 2)) .skew .dense 4 4 4) :=
  le_trans (by decide) (StructuredMatrixProducts.R003052.borderRank_ge (ZMod 2))

end StructuredMatrixProducts.R003054
