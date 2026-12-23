import StructuredMatrixProducts.R002992.Main

/-! Over the field with two elements, the product of an upper triangular `4 × 4` matrix and a lower triangular `4 × 4` matrix has tensor rank at least 16, by the certificate of `StructuredMatrixProducts.R002992`. -/

namespace StructuredMatrixProducts.R002998

open OpenTanuki

/-- Over the field with two elements, the product of an upper triangular `4 × 4` matrix and a lower triangular `4 × 4` matrix has tensor rank at least 16. -/
theorem main :
    16 ≤ tensorRank (structuredProduct (R := (ZMod 2)) .upper .lower 4 4 4) :=
  le_trans (by decide) ((StructuredMatrixProducts.R002992.borderRank_ge (ZMod 2)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002998
