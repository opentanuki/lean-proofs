import StructuredMatrixProducts.R002992.Main

/-! Over the field with two elements, the product of an upper triangular `4 × 4` matrix and a lower triangular `4 × 4` matrix has border rank at least 16, by the certificate of `StructuredMatrixProducts.R002992`. -/

namespace StructuredMatrixProducts.R003000

open OpenTanuki

/-- Over the field with two elements, the product of an upper triangular `4 × 4` matrix and a lower triangular `4 × 4` matrix has border rank at least 16. -/
theorem main :
    16 ≤ borderRank (structuredProduct (R := (ZMod 2)) .upper .lower 4 4 4) :=
  le_trans (by decide) (StructuredMatrixProducts.R002992.borderRank_ge (ZMod 2))

end StructuredMatrixProducts.R003000
