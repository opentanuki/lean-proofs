import MatrixAlgebras.R002963.Main

/-! Over the field with three elements, the product of an upper triangular 4 × 4 matrix and a dense 4 × 4 matrix has border rank at most 34. -/

namespace MatrixAlgebras.R002977

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 34. -/
theorem main : borderRank (Tensor.upperTimesDense (R := ZMod 3) 4 4) ≤ 34 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002963.rank_le (ZMod 3))

end MatrixAlgebras.R002977
