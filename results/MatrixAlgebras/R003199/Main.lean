import MatrixAlgebras.R003191.Main

/-! Over the field with three elements, the product of an upper triangular and a diagonal-plus-skew 5 × 5 matrix has border rank at most 54. -/

namespace MatrixAlgebras.R003199

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 54. -/
theorem main : borderRank (Tensor.upperTimesDiagSkew (R := ZMod 3) 5) ≤ 54 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003191.rank_le (ZMod 3))

end MatrixAlgebras.R003199
