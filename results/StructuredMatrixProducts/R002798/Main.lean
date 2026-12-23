import StructuredMatrixProducts.R002790.Main

/-! Over the field with three elements, the product of an upper triangular `3 × 3` matrix and a diagonal-plus-skew `3 × 3` matrix has border rank at least 10, by the certificate of `StructuredMatrixProducts.R002790`. -/

namespace StructuredMatrixProducts.R002798

open OpenTanuki

/-- Over the field with three elements, the product of an upper triangular `3 × 3` matrix and a diagonal-plus-skew `3 × 3` matrix has border rank at least 10. -/
theorem main :
    10 ≤ borderRank (structuredProduct (R := (ZMod 3)) .upper .diagSkew 3 3 3) :=
  le_trans (by decide) (StructuredMatrixProducts.R002790.borderRank_ge (ZMod 3))

end StructuredMatrixProducts.R002798
