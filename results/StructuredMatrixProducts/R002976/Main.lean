import StructuredMatrixProducts.R002962.Main

/-! Over the field with three elements, the product of an upper triangular `4 × 4` matrix and a dense `4 × 4` matrix has border rank at least 22, by the certificate of `StructuredMatrixProducts.R002962`. -/

namespace StructuredMatrixProducts.R002976

open OpenTanuki

/-- Over the field with three elements, the product of an upper triangular `4 × 4` matrix and a dense `4 × 4` matrix has border rank at least 22. -/
theorem main :
    22 ≤ borderRank (structuredProduct (R := (ZMod 3)) .upper .dense 4 4 4) :=
  le_trans (by decide) (StructuredMatrixProducts.R002962.borderRank_ge (ZMod 3))

end StructuredMatrixProducts.R002976
