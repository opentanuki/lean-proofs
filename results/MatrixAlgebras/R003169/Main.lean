import MatrixAlgebras.R003155.Main

/-! Over the field with three elements, the product of a symmetric and a zero-diagonal skew-symmetric 5 × 5 matrix has border rank at most 50. -/

namespace MatrixAlgebras.R003169

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 50. -/
theorem main : borderRank (Tensor.symmetricTimesSkew (R := ZMod 3) 5) ≤ 50 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003155.rank_le (ZMod 3))

end MatrixAlgebras.R003169
