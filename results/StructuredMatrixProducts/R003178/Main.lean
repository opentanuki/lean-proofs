import StructuredMatrixProducts.R003172.Main

/-! Over the field with two elements, the product of an upper triangular `5 × 5` matrix and a dense `5 × 5` matrix has tensor rank at least 35, by the certificate of `StructuredMatrixProducts.R003172`. -/

namespace StructuredMatrixProducts.R003178

open OpenTanuki

/-- Over the field with two elements, the product of an upper triangular `5 × 5` matrix and a dense `5 × 5` matrix has tensor rank at least 35. -/
theorem main :
    35 ≤ tensorRank (structuredProduct (R := (ZMod 2)) .upper .dense 5 5 5) :=
  le_trans (by decide) ((StructuredMatrixProducts.R003172.borderRank_ge (ZMod 2)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R003178
