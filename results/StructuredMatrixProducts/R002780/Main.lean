import StructuredMatrixProducts.R002772.Main

/-! Over the field with two elements, the product of an upper triangular `3 × 3` matrix and a dense `3 × 3` matrix has border rank at least 11, by the certificate of `StructuredMatrixProducts.R002772`. -/

namespace StructuredMatrixProducts.R002780

open OpenTanuki

/-- Over the field with two elements, the product of an upper triangular `3 × 3` matrix and a dense `3 × 3` matrix has border rank at least 11. -/
theorem main :
    11 ≤ borderRank (structuredProduct (R := (ZMod 2)) .upper .dense 3 3 3) :=
  le_trans (by decide) (StructuredMatrixProducts.R002772.borderRank_ge (ZMod 2))

end StructuredMatrixProducts.R002780
