import MatrixAlgebras.R003095.Main

/-! Over the field with three elements, the product of two diagonal-plus-skew 5 × 5 matrices has tensor rank at most 68. -/

namespace MatrixAlgebras.R003101

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 68. -/
theorem main : tensorRank (Tensor.diagSkewTimesDiagSkew (R := ZMod 3) 5) ≤ 68 :=
  MatrixAlgebras.R003095.rank_le (ZMod 3)

end MatrixAlgebras.R003101
