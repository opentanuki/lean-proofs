import StructuredMatrixProducts.R003172.Main

/-! Over every field of characteristic zero, the product of an upper triangular `5 × 5` matrix and a dense `5 × 5` matrix has border rank at least 37, by the certificate of `StructuredMatrixProducts.R003172`. -/

namespace StructuredMatrixProducts.R003174

open OpenTanuki

/-- Over every field of characteristic zero, the product of an upper triangular `5 × 5` matrix and a dense `5 × 5` matrix has border rank at least 37. -/
theorem main (F : Type) [Field F] [CharZero F] :
    37 ≤ borderRank (structuredProduct (R := F) .upper .dense 5 5 5) :=
  le_trans (by decide) (StructuredMatrixProducts.R003172.borderRank_ge F)

end StructuredMatrixProducts.R003174
