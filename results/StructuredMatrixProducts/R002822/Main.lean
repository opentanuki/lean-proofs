import StructuredMatrixProducts.R002814.Main

/-! Over the field with two elements, the product of an upper triangular `3 × 3` matrix and a symmetric `3 × 3` matrix has border rank at least 10, by the certificate of `StructuredMatrixProducts.R002814`. -/

namespace StructuredMatrixProducts.R002822

open OpenTanuki

/-- Over the field with two elements, the product of an upper triangular `3 × 3` matrix and a symmetric `3 × 3` matrix has border rank at least 10. -/
theorem main :
    10 ≤ borderRank (structuredProduct (R := (ZMod 2)) .upper .symmetric 3 3 3) :=
  le_trans (by decide) (StructuredMatrixProducts.R002814.borderRank_ge (ZMod 2))

end StructuredMatrixProducts.R002822
