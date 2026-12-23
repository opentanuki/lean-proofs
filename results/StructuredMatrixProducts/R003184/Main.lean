import StructuredMatrixProducts.R003172.Main

/-! Over the field with three elements, the product of an upper triangular `5 × 5` matrix and a dense `5 × 5` matrix has tensor rank at least 37, by the certificate of `StructuredMatrixProducts.R003172`. -/

namespace StructuredMatrixProducts.R003184

open OpenTanuki

/-- Over the field with three elements, the product of an upper triangular `5 × 5` matrix and a dense `5 × 5` matrix has tensor rank at least 37. -/
theorem main :
    37 ≤ tensorRank (structuredProduct (R := (ZMod 3)) .upper .dense 5 5 5) :=
  le_trans (by decide) ((StructuredMatrixProducts.R003172.borderRank_ge (ZMod 3)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R003184
