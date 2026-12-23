import StructuredMatrixProducts.R002772.Main

/-! Over the field with three elements, the product of an upper triangular `3 × 3` matrix and a dense `3 × 3` matrix has border rank at least 12, by the certificate of `StructuredMatrixProducts.R002772`. -/

namespace StructuredMatrixProducts.R002786

open OpenTanuki

/-- Over the field with three elements, the product of an upper triangular `3 × 3` matrix and a dense `3 × 3` matrix has border rank at least 12. -/
theorem main :
    12 ≤ borderRank (structuredProduct (R := (ZMod 3)) .upper .dense 3 3 3) :=
  le_trans (by decide) (StructuredMatrixProducts.R002772.borderRank_ge (ZMod 3))

end StructuredMatrixProducts.R002786
