import StructuredMatrixProducts.R002622.Main

/-! Over every field of characteristic zero, the product of an upper triangular `2 × 2` matrix and a lower triangular `2 × 2` matrix has border rank at least 4, by the certificate of `StructuredMatrixProducts.R002622`. -/

namespace StructuredMatrixProducts.R002624

open OpenTanuki

/-- Over every field of characteristic zero, the product of an upper triangular `2 × 2` matrix and a lower triangular `2 × 2` matrix has border rank at least 4. -/
theorem main (F : Type) [Field F] [CharZero F] :
    4 ≤ borderRank (structuredProduct (R := F) .upper .lower 2 2 2) :=
  le_trans (by decide) (StructuredMatrixProducts.R002622.borderRank_ge F)

end StructuredMatrixProducts.R002624
