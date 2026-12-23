import StructuredMatrixProducts.R003010.Main

/-! Over the field with three elements, the product of an upper triangular `4 × 4` matrix and a symmetric `4 × 4` matrix has border rank at least 17, by the certificate of `StructuredMatrixProducts.R003010`. -/

namespace StructuredMatrixProducts.R003024

open OpenTanuki

/-- Over the field with three elements, the product of an upper triangular `4 × 4` matrix and a symmetric `4 × 4` matrix has border rank at least 17. -/
theorem main :
    17 ≤ borderRank (structuredProduct (R := (ZMod 3)) .upper .symmetric 4 4 4) :=
  le_trans (by decide) (StructuredMatrixProducts.R003010.borderRank_ge (ZMod 3))

end StructuredMatrixProducts.R003024
