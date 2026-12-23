import StructuredMatrixProducts.R002622.Main

/-! Over the field with three elements, the product of an upper triangular `2 × 2` matrix and a lower triangular `2 × 2` matrix has border rank at least 4, by the certificate of `StructuredMatrixProducts.R002622`. -/

namespace StructuredMatrixProducts.R002636

open OpenTanuki

/-- Over the field with three elements, the product of an upper triangular `2 × 2` matrix and a lower triangular `2 × 2` matrix has border rank at least 4. -/
theorem main :
    4 ≤ borderRank (structuredProduct (R := (ZMod 3)) .upper .lower 2 2 2) :=
  le_trans (by decide) (StructuredMatrixProducts.R002622.borderRank_ge (ZMod 3))

end StructuredMatrixProducts.R002636
