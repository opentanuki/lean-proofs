import StructuredMatrixProducts.R002926.Main

/-! Over the field with two elements, the product of two symmetric `4 × 4` matrices has tensor rank at least 17, by the certificate of `StructuredMatrixProducts.R002926`. -/

namespace StructuredMatrixProducts.R002932

open OpenTanuki

/-- Over the field with two elements, the product of two symmetric `4 × 4` matrices has tensor rank at least 17. -/
theorem main :
    17 ≤ tensorRank (structuredProduct (R := (ZMod 2)) .symmetric .symmetric 4 4 4) :=
  le_trans (by decide) ((StructuredMatrixProducts.R002926.borderRank_ge (ZMod 2)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002932
