import MatrixAlgebras.R003173.Main

/-! Over the field with two elements, the product of an upper triangular 5 × 5 matrix and a dense 5 × 5 matrix has border rank at most 63. -/

namespace MatrixAlgebras.R003181

open OpenTanuki

/-- Over the field with two elements, the product has border rank at most 63. -/
theorem main : borderRank (Tensor.upperTimesDense (R := ZMod 2) 5 5) ≤ 63 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003173.rank_le (ZMod 2))

end MatrixAlgebras.R003181
