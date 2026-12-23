import StructuredMatrixProducts.R003046.Main

/-! Over every field of characteristic zero, the product of a zero-diagonal skew-symmetric `4 × 4` matrix and a dense `4 × 4` matrix has border rank at least 27, by the certificate of `StructuredMatrixProducts.R003046`. -/

namespace StructuredMatrixProducts.R003048

open OpenTanuki

/-- Over every field of characteristic zero, the product of a zero-diagonal skew-symmetric `4 × 4` matrix and a dense `4 × 4` matrix has border rank at least 27. -/
theorem main (F : Type) [Field F] [CharZero F] :
    27 ≤ borderRank (structuredProduct (R := F) .skew .dense 4 4 4) :=
  StructuredMatrixProducts.R003046.borderRank_ge F (Int.cast_ne_zero.mpr (by norm_num))

end StructuredMatrixProducts.R003048
