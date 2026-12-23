import MatrixAlgebras.R003155.Main

/-! Over the field with two elements, the product of a symmetric and a zero-diagonal skew-symmetric 5 × 5 matrix has border rank at most 50. -/

namespace MatrixAlgebras.R003163

open OpenTanuki

/-- Over the field with two elements, the product has border rank at most 50. -/
theorem main : borderRank (Tensor.symmetricTimesSkew (R := ZMod 2) 5) ≤ 50 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003155.rank_le (ZMod 2))

end MatrixAlgebras.R003163
