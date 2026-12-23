import StructuredMatrixProducts.R002992.Main

/-! Over every field of characteristic zero, the product of an upper triangular `4 × 4` matrix and a lower triangular `4 × 4` matrix has border rank at least 16, by the certificate of `StructuredMatrixProducts.R002992`. -/

namespace StructuredMatrixProducts.R002994

open OpenTanuki

/-- Over every field of characteristic zero, the product of an upper triangular `4 × 4` matrix and a lower triangular `4 × 4` matrix has border rank at least 16. -/
theorem main (F : Type) [Field F] [CharZero F] :
    16 ≤ borderRank (structuredProduct (R := F) .upper .lower 4 4 4) :=
  le_trans (by decide) (StructuredMatrixProducts.R002992.borderRank_ge F)

end StructuredMatrixProducts.R002994
