import MatrixAlgebras.R003125.Main

/-! Over the field with three elements, the product of a symmetric and a diagonal-plus-skew 5 × 5 matrix has border rank at most 64. -/

namespace MatrixAlgebras.R003133

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 64. -/
theorem main : borderRank (Tensor.symmetricTimesDiagSkew (R := ZMod 3) 5) ≤ 64 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003125.rank_le (ZMod 3))

end MatrixAlgebras.R003133
