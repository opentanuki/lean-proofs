import MatrixAlgebras.R002839.Main

/-! Over the field with two elements, the product of an upper triangular and a zero-diagonal skew-symmetric 3 × 3 matrix has border rank at most 11. -/

namespace MatrixAlgebras.R002841

open OpenTanuki

/-- Over the field with two elements, the product has border rank at most 11. -/
theorem main : borderRank (Tensor.upperTimesSkew (R := ZMod 2) 3) ≤ 11 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002839.rank_le (ZMod 2))

end MatrixAlgebras.R002841
