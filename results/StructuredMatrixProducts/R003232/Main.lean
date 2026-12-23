import StructuredMatrixProducts.R003220.Main

/-! Over the field with three elements, the product of an upper triangular `5 × 5` matrix and a symmetric `5 × 5` matrix has tensor rank at least 25, by the certificate of `StructuredMatrixProducts.R003220`. -/

namespace StructuredMatrixProducts.R003232

open OpenTanuki

/-- Over the field with three elements, the product of an upper triangular `5 × 5` matrix and a symmetric `5 × 5` matrix has tensor rank at least 25. -/
theorem main :
    25 ≤ tensorRank (structuredProduct (R := (ZMod 3)) .upper .symmetric 5 5 5) :=
  le_trans (by decide) ((StructuredMatrixProducts.R003220.borderRank_ge (ZMod 3)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R003232
