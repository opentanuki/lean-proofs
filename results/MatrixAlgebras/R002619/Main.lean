import MatrixAlgebras.R002605.Main

/-! Over the field with three elements, the product of an upper triangular 2 × 2 matrix and a dense 2 × 2 matrix has border rank at most 6. -/

namespace MatrixAlgebras.R002619

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 6. -/
theorem main : borderRank (Tensor.upperTimesDense (R := ZMod 3) 2 2) ≤ 6 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002605.rank_le (ZMod 3))

end MatrixAlgebras.R002619
