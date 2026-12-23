import StructuredMatrixProducts.R003154.Main

/-! Over every field of characteristic zero, the product of a symmetric `5 × 5` matrix and a zero-diagonal skew-symmetric `5 × 5` matrix has border rank at least 25, by the certificate of `StructuredMatrixProducts.R003154`. -/

namespace StructuredMatrixProducts.R003156

open OpenTanuki

/-- Over every field of characteristic zero, the product of a symmetric `5 × 5` matrix and a zero-diagonal skew-symmetric `5 × 5` matrix has border rank at least 25. -/
theorem main (F : Type) [Field F] [CharZero F] :
    25 ≤ borderRank (structuredProduct (R := F) .symmetric .skew 5 5 5) :=
  le_trans (by decide) (StructuredMatrixProducts.R003154.borderRank_ge F)

end StructuredMatrixProducts.R003156
