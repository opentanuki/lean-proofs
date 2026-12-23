import MatrixAlgebras.R003029.Main

/-! Over the field with three elements, the product of an upper triangular and a zero-diagonal skew-symmetric 4 × 4 matrix has border rank at most 24. -/

namespace MatrixAlgebras.R003043

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 24. -/
theorem main : borderRank (Tensor.upperTimesSkew (R := ZMod 3) 4) ≤ 24 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003029.rank_le (ZMod 3))

end MatrixAlgebras.R003043
