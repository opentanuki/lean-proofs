import MatrixAlgebras.R003107.Main

/-! Over the field with two elements, the product of a symmetric 5 × 5 matrix and a dense 5 × 5 matrix has border rank at most 75. -/

namespace MatrixAlgebras.R003115

open OpenTanuki

/-- Over the field with two elements, the product has border rank at most 75. -/
theorem main : borderRank (Tensor.symmetricTimesDense (R := ZMod 2) 5 5) ≤ 75 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003107.rank_le (ZMod 2))

end MatrixAlgebras.R003115
