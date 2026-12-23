import StructuredMatrixProducts.R002604.Main

/-! Over the field with three elements, the product of an upper triangular `2 × 2` matrix and a dense `2 × 2` matrix has tensor rank at least 5, by the certificate of `StructuredMatrixProducts.R002604`. -/

namespace StructuredMatrixProducts.R002616

open OpenTanuki

/-- Over the field with three elements, the product of an upper triangular `2 × 2` matrix and a dense `2 × 2` matrix has tensor rank at least 5. -/
theorem main :
    5 ≤ tensorRank (structuredProduct (R := (ZMod 3)) .upper .dense 2 2 2) :=
  le_trans (by decide) ((StructuredMatrixProducts.R002604.borderRank_ge (ZMod 3)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002616
