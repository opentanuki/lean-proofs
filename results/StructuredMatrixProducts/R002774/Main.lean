import StructuredMatrixProducts.R002772.Main

/-! Over every field of characteristic zero, the product of an upper triangular `3 × 3` matrix and a dense `3 × 3` matrix has border rank at least 12, by the certificate of `StructuredMatrixProducts.R002772`. -/

namespace StructuredMatrixProducts.R002774

open OpenTanuki

/-- Over every field of characteristic zero, the product of an upper triangular `3 × 3` matrix and a dense `3 × 3` matrix has border rank at least 12. -/
theorem main (F : Type) [Field F] [CharZero F] :
    12 ≤ borderRank (structuredProduct (R := F) .upper .dense 3 3 3) :=
  le_trans (by decide) (StructuredMatrixProducts.R002772.borderRank_ge F)

end StructuredMatrixProducts.R002774
