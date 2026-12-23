import StructuredMatrixProducts.R002622.Main

/-! Over the field with two elements, the product of an upper triangular `2 × 2` matrix and a lower triangular `2 × 2` matrix has tensor rank at least 4, by the certificate of `StructuredMatrixProducts.R002622`. -/

namespace StructuredMatrixProducts.R002628

open OpenTanuki

/-- Over the field with two elements, the product of an upper triangular `2 × 2` matrix and a lower triangular `2 × 2` matrix has tensor rank at least 4. -/
theorem main :
    4 ≤ tensorRank (structuredProduct (R := (ZMod 2)) .upper .lower 2 2 2) :=
  le_trans (by decide) ((StructuredMatrixProducts.R002622.borderRank_ge (ZMod 2)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002628
