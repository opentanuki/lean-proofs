import MatrixAlgebras.R003239.Main

/-! Over the field with two elements, the product of an upper triangular and a zero-diagonal skew-symmetric 5 × 5 matrix has border rank at most 45. -/

namespace MatrixAlgebras.R003247

open OpenTanuki

/-- Over the field with two elements, the product has border rank at most 45. -/
theorem main : borderRank (Tensor.upperTimesSkew (R := ZMod 2) 5) ≤ 45 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003239.rank_le (ZMod 2))

end MatrixAlgebras.R003247
