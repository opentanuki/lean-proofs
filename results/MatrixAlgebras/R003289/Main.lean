import MatrixAlgebras.R003275.Main

/-! Over the field with three elements, the product of two zero-diagonal skew-symmetric 5 × 5 matrices has border rank at most 48. -/

namespace MatrixAlgebras.R003289

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 48. -/
theorem main : borderRank (Tensor.skewTimesSkew (R := ZMod 3) 5) ≤ 48 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003275.rank_le (ZMod 3))

end MatrixAlgebras.R003289
