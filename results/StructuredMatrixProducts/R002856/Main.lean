import StructuredMatrixProducts.R002854.Main

/-! Over the field with two elements, the product of a zero-diagonal skew-symmetric `3 × 3` matrix and a dense `3 × 3` matrix has border rank at least 9, by the certificate of `StructuredMatrixProducts.R002854`. -/

namespace StructuredMatrixProducts.R002856

open OpenTanuki

/-- Over the field with two elements, the product of a zero-diagonal skew-symmetric `3 × 3` matrix and a dense `3 × 3` matrix has border rank at least 9. -/
theorem main :
    9 ≤ borderRank (structuredProduct (R := (ZMod 2)) .skew .dense 3 3 3) :=
  le_trans (by decide) (StructuredMatrixProducts.R002854.borderRank_ge (ZMod 2))

end StructuredMatrixProducts.R002856
