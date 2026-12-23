import MatrixAlgebras.R002773.Main

/-! Over the field with three elements, the product of an upper triangular 3 × 3 matrix and a dense 3 × 3 matrix has border rank at most 17. -/

namespace MatrixAlgebras.R002787

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 17. -/
theorem main : borderRank (Tensor.upperTimesDense (R := ZMod 3) 3 3) ≤ 17 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002773.rank_le (ZMod 3))

end MatrixAlgebras.R002787
