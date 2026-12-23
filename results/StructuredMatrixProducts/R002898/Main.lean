import StructuredMatrixProducts.R002896.Main

/-! Over every field of characteristic zero, the product of a symmetric `4 × 4` matrix and a dense `4 × 4` matrix has border rank at least 27, by the certificate of `StructuredMatrixProducts.R002896`. -/

namespace StructuredMatrixProducts.R002898

open OpenTanuki

/-- Over every field of characteristic zero, the product of a symmetric `4 × 4` matrix and a dense `4 × 4` matrix has border rank at least 27. -/
    theorem main (F : Type) [Field F] [CharZero F] :
        27 ≤ borderRank (structuredProduct (R := F) .symmetric .dense 4 4 4) :=
      le_trans (by decide) (StructuredMatrixProducts.R002896.borderRank_ge F)

end StructuredMatrixProducts.R002898
