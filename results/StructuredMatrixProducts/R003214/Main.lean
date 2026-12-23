import StructuredMatrixProducts.R003202.Main

/-! Over the field with three elements, the product of an upper triangular `5 × 5` matrix and a lower triangular `5 × 5` matrix has tensor rank at least 25, by the certificate of `StructuredMatrixProducts.R003202`. -/

namespace StructuredMatrixProducts.R003214

open OpenTanuki

/-- Over the field with three elements, the product of an upper triangular `5 × 5` matrix and a lower triangular `5 × 5` matrix has tensor rank at least 25. -/
theorem main :
    25 ≤ tensorRank (structuredProduct (R := (ZMod 3)) .upper .lower 5 5 5) :=
  le_trans (by decide) ((StructuredMatrixProducts.R003202.borderRank_ge (ZMod 3)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R003214
