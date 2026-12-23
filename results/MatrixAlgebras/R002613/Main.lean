import MatrixAlgebras.R002605.Main

/-! Over the field with two elements, the product of an upper triangular 2 × 2 matrix and a dense 2 × 2 matrix has border rank at most 6. -/

namespace MatrixAlgebras.R002613

open OpenTanuki

/-- Over the field with two elements, the product has border rank at most 6. -/
theorem main : borderRank (Tensor.upperTimesDense (R := ZMod 2) 2 2) ≤ 6 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002605.rank_le (ZMod 2))

end MatrixAlgebras.R002613
