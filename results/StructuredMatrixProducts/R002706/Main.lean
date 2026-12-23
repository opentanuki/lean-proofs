import StructuredMatrixProducts.R002700.Main

/-! Over the field with three elements, the product of two diagonal-plus-skew `3 × 3` matrices has tensor rank at least 10, by the certificate of `StructuredMatrixProducts.R002700`. -/

namespace StructuredMatrixProducts.R002706

open OpenTanuki

/-- Over the field with three elements, the product of two diagonal-plus-skew `3 × 3` matrices has tensor rank at least 10. -/
theorem main :
    10 ≤ tensorRank (structuredProduct (R := (ZMod 3)) .diagSkew .diagSkew 3 3 3) :=
  le_trans (by decide) ((StructuredMatrixProducts.R002700.borderRank_ge (ZMod 3)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002706
