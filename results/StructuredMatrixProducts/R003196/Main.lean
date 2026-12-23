import StructuredMatrixProducts.R003190.Main

/-! Over the field with three elements, the product of an upper triangular `5 × 5` matrix and a diagonal-plus-skew `5 × 5` matrix has tensor rank at least 25, by the certificate of `StructuredMatrixProducts.R003190`. -/

namespace StructuredMatrixProducts.R003196

open OpenTanuki

/-- Over the field with three elements, the product of an upper triangular `5 × 5` matrix and a diagonal-plus-skew `5 × 5` matrix has tensor rank at least 25. -/
theorem main :
    25 ≤ tensorRank (structuredProduct (R := (ZMod 3)) .upper .diagSkew 5 5 5) :=
  le_trans (by decide) ((StructuredMatrixProducts.R003190.borderRank_ge (ZMod 3)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R003196
