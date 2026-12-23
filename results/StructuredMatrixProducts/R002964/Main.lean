import StructuredMatrixProducts.R002962.Main

/-! Over every field of characteristic zero, the product of an upper triangular `4 × 4` matrix and a dense `4 × 4` matrix has border rank at least 23, by the certificate of `StructuredMatrixProducts.R002962`. -/

namespace StructuredMatrixProducts.R002964

open OpenTanuki

/-- Over every field of characteristic zero, the product of an upper triangular `4 × 4` matrix and a dense `4 × 4` matrix has border rank at least 23. -/
theorem main (F : Type) [Field F] [CharZero F] :
    23 ≤ borderRank (structuredProduct (R := F) .upper .dense 4 4 4) :=
  le_trans (by decide) (StructuredMatrixProducts.R002962.borderRank_ge F)

end StructuredMatrixProducts.R002964
