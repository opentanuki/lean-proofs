import MatrixAlgebras.R002569.Main

/-! Over the field with two elements, the product of a symmetric 2 × 2 matrix and a dense 2 × 2 matrix has border rank at most 6. -/

namespace MatrixAlgebras.R002571

open OpenTanuki

/-- Over the field with two elements, the product has border rank at most 6. -/
theorem main : borderRank (Tensor.symmetricTimesDense (R := ZMod 2) 2 2) ≤ 6 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002569.rank_le (ZMod 2))

end MatrixAlgebras.R002571
