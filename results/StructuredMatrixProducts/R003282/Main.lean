import StructuredMatrixProducts.R003274.Main

/-! Over the field with two elements, the product of two zero-diagonal skew-symmetric `5 × 5` matrices has border rank at least 24, by the certificate of `StructuredMatrixProducts.R003274`. -/

namespace StructuredMatrixProducts.R003282

open OpenTanuki

/-- Over the field with two elements, the product of two zero-diagonal skew-symmetric `5 × 5` matrices has border rank at least 24. -/
theorem main :
    24 ≤ borderRank (structuredProduct (R := (ZMod 2)) .skew .skew 5 5 5) :=
  le_trans (by decide) (StructuredMatrixProducts.R003274.borderRank_ge (ZMod 2))

end StructuredMatrixProducts.R003282
