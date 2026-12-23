import StructuredMatrixProducts.R003112.Main

/-! Over the field with two elements, the product of a symmetric `5 × 5` matrix and a dense `5 × 5` matrix has border rank at least 40, by the certificate of `StructuredMatrixProducts.R003112`. -/

namespace StructuredMatrixProducts.R003114

open OpenTanuki

/-- Over the field with two elements, the product of a symmetric `5 × 5` matrix and a dense `5 × 5` matrix has border rank at least 40. -/
theorem main :
    40 ≤ borderRank (structuredProduct (R := (ZMod 2)) .symmetric .dense 5 5 5) :=
  le_trans (by decide) (StructuredMatrixProducts.R003112.borderRank_ge (ZMod 2))

end StructuredMatrixProducts.R003114
