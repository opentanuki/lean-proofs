import StructuredMatrixProducts.R003256.Main

/-! Over the field with two elements, the product of a zero-diagonal skew-symmetric `5 × 5` matrix and a dense `5 × 5` matrix has tensor rank at least 40, by the certificate of `StructuredMatrixProducts.R003256`. -/

namespace StructuredMatrixProducts.R003262

open OpenTanuki

/-- Over the field with two elements, the product of a zero-diagonal skew-symmetric `5 × 5` matrix and a dense `5 × 5` matrix has tensor rank at least 40. -/
    theorem main :
        40 ≤ tensorRank (structuredProduct (R := (ZMod 2)) .skew .dense 5 5 5) :=
      le_trans (by decide) ((StructuredMatrixProducts.R003256.borderRank_ge (ZMod 2)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R003262
