import MatrixAlgebras.R002755.Main

/-! Over the field with three elements, the product of a symmetric and a zero-diagonal skew-symmetric 3 × 3 matrix has border rank at most 11. -/

namespace MatrixAlgebras.R002769

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 11. -/
theorem main : borderRank (Tensor.symmetricTimesSkew (R := ZMod 3) 3) ≤ 11 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002755.rank_le (ZMod 3))

end MatrixAlgebras.R002769
