import MatrixAlgebras.R002897.Main

/-! Over the field with three elements, the product of a symmetric 4 × 4 matrix and a dense 4 × 4 matrix has border rank at most 40. -/

namespace MatrixAlgebras.R002911

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 40. -/
theorem main : borderRank (Tensor.symmetricTimesDense (R := ZMod 3) 4 4) ≤ 40 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002897.rank_le (ZMod 3))

end MatrixAlgebras.R002911
