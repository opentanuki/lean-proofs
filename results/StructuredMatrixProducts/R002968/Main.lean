import StructuredMatrixProducts.R002962.Main

/-! Over the field with two elements, the product of an upper triangular `4 × 4` matrix and a dense `4 × 4` matrix has tensor rank at least 22, by the certificate of `StructuredMatrixProducts.R002962`. -/

namespace StructuredMatrixProducts.R002968

open OpenTanuki

/-- Over the field with two elements, the product of an upper triangular `4 × 4` matrix and a dense `4 × 4` matrix has tensor rank at least 22. -/
theorem main :
    22 ≤ tensorRank (structuredProduct (R := (ZMod 2)) .upper .dense 4 4 4) :=
  le_trans (by decide) ((StructuredMatrixProducts.R002962.borderRank_ge (ZMod 2)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002968
