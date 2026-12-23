import MatrixAlgebras.R003095.Main

/-! Over the field with three elements, the product of two diagonal-plus-skew 5 × 5 matrices has border rank at most 68. -/

namespace MatrixAlgebras.R003103

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 68. -/
theorem main : borderRank (Tensor.diagSkewTimesDiagSkew (R := ZMod 3) 5) ≤ 68 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003095.rank_le (ZMod 3))

end MatrixAlgebras.R003103
