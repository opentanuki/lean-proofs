import MatrixAlgebras.R003257.Main

/-! Over the field with three elements, the product of a zero-diagonal skew-symmetric 5 × 5 matrix and a dense 5 × 5 matrix has border rank at most 70. -/

namespace MatrixAlgebras.R003271

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 70. -/
theorem main : borderRank (Tensor.skewTimesDense (R := ZMod 3) 5 5) ≤ 70 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003257.rank_le (ZMod 3))

end MatrixAlgebras.R003271
