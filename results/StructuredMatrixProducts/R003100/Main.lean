import StructuredMatrixProducts.R003094.Main

/-! Over the field with three elements, the product of two diagonal-plus-skew `5 × 5` matrices has tensor rank at least 25, by the certificate of `StructuredMatrixProducts.R003094`. -/

namespace StructuredMatrixProducts.R003100

open OpenTanuki

/-- Over the field with three elements, the product of two diagonal-plus-skew `5 × 5` matrices has tensor rank at least 25. -/
theorem main :
    25 ≤ tensorRank (structuredProduct (R := (ZMod 3)) .diagSkew .diagSkew 5 5 5) :=
  le_trans (by decide) ((StructuredMatrixProducts.R003094.borderRank_ge (ZMod 3)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R003100
