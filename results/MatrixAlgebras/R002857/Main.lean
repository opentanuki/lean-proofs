import MatrixAlgebras.R002855.Main

/-! Over the field with two elements, the product of a zero-diagonal skew-symmetric 3 × 3 matrix and a dense 3 × 3 matrix has border rank at most 15. -/

namespace MatrixAlgebras.R002857

open OpenTanuki

/-- Over the field with two elements, the product has border rank at most 15. -/
theorem main : borderRank (Tensor.skewTimesDense (R := ZMod 2) 3 3) ≤ 15 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002855.rank_le (ZMod 2))

end MatrixAlgebras.R002857
