import MatrixAlgebras.R002803.Main

/-! Over the field with three elements, the product of an upper triangular and a lower triangular 3 × 3 matrix has border rank at most 13. -/

namespace MatrixAlgebras.R002811

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 13. -/
theorem main : borderRank (Tensor.upperTimesLower (R := ZMod 3) 3) ≤ 13 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002803.rank_le (ZMod 3))

end MatrixAlgebras.R002811
