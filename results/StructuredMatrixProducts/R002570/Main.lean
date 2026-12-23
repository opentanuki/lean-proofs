import StructuredMatrixProducts.R002568.Main

/-! Over the field with two elements, the product of a symmetric `2 × 2` matrix and a dense `2 × 2` matrix has border rank at least 4, by the certificate of `StructuredMatrixProducts.R002568`. -/

namespace StructuredMatrixProducts.R002570

open OpenTanuki

/-- Over the field with two elements, the product of a symmetric `2 × 2` matrix and a dense `2 × 2` matrix has border rank at least 4. -/
theorem main :
    4 ≤ borderRank (structuredProduct (R := (ZMod 2)) .symmetric .dense 2 2 2) :=
  le_trans (by decide) (StructuredMatrixProducts.R002568.borderRank_ge (ZMod 2))

end StructuredMatrixProducts.R002570
