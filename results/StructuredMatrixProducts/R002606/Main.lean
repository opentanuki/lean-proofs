import StructuredMatrixProducts.R002604.Main

/-! Over every field of characteristic zero, the product of an upper triangular `2 × 2` matrix and a dense `2 × 2` matrix has border rank at least 5, by the certificate of `StructuredMatrixProducts.R002604`. -/

namespace StructuredMatrixProducts.R002606

open OpenTanuki

/-- Over every field of characteristic zero, the product of an upper triangular `2 × 2` matrix and a dense `2 × 2` matrix has border rank at least 5. -/
theorem main (F : Type) [Field F] [CharZero F] :
    5 ≤ borderRank (structuredProduct (R := F) .upper .dense 2 2 2) :=
  le_trans (by decide) (StructuredMatrixProducts.R002604.borderRank_ge F)

end StructuredMatrixProducts.R002606
