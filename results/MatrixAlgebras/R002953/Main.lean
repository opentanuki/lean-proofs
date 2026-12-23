import MatrixAlgebras.R002951.Main

/-! Over the field with two elements, the product of a symmetric and a zero-diagonal skew-symmetric 4 × 4 matrix has border rank at most 26. -/

namespace MatrixAlgebras.R002953

open OpenTanuki

/-- Over the field with two elements, the product has border rank at most 26. -/
theorem main : borderRank (Tensor.symmetricTimesSkew (R := ZMod 2) 4) ≤ 26 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002951.rank_le (ZMod 2))

end MatrixAlgebras.R002953
