import StructuredMatrixProducts.R002896.Main

/-! Over the field with two elements, the product of a symmetric `4 × 4` matrix and a dense `4 × 4` matrix has tensor rank at least 27, by the certificate of `StructuredMatrixProducts.R002896`. -/

namespace StructuredMatrixProducts.R002902

open OpenTanuki

/-- Over the field with two elements, the product of a symmetric `4 × 4` matrix and a dense `4 × 4` matrix has tensor rank at least 27. -/
    theorem main :
        27 ≤ tensorRank (structuredProduct (R := (ZMod 2)) .symmetric .dense 4 4 4) :=
      le_trans (by decide) ((StructuredMatrixProducts.R002896.borderRank_ge (ZMod 2)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002902
