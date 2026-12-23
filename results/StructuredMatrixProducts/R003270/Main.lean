import StructuredMatrixProducts.R003256.Main

/-! Over the field with three elements, the product of a zero-diagonal skew-symmetric `5 × 5` matrix and a dense `5 × 5` matrix has border rank at least 40, by the certificate of `StructuredMatrixProducts.R003256`. -/

namespace StructuredMatrixProducts.R003270

open OpenTanuki

/-- Over the field with three elements, the product of a zero-diagonal skew-symmetric `5 × 5` matrix and a dense `5 × 5` matrix has border rank at least 40. -/
    theorem main :
        40 ≤ borderRank (structuredProduct (R := (ZMod 3)) .skew .dense 5 5 5) :=
      le_trans (by decide) (StructuredMatrixProducts.R003256.borderRank_ge (ZMod 3))

end StructuredMatrixProducts.R003270
