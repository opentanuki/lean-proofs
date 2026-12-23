import StructuredMatrixProducts.R003256.Main

/-! Over every field of characteristic zero, the product of a zero-diagonal skew-symmetric `5 × 5` matrix and a dense `5 × 5` matrix has border rank at least 40, by the certificate of `StructuredMatrixProducts.R003256`. -/

namespace StructuredMatrixProducts.R003258

open OpenTanuki

/-- Over every field of characteristic zero, the product of a zero-diagonal skew-symmetric `5 × 5` matrix and a dense `5 × 5` matrix has border rank at least 40. -/
    theorem main (F : Type) [Field F] [CharZero F] :
        40 ≤ borderRank (structuredProduct (R := F) .skew .dense 5 5 5) :=
      le_trans (by decide) (StructuredMatrixProducts.R003256.borderRank_ge F)

end StructuredMatrixProducts.R003258
