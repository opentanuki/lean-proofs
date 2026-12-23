import MatrixAlgebras.R002815.Main

/-! Over the field with two elements, the product of an upper triangular and a symmetric 3 × 3 matrix has border rank at most 14. -/

namespace MatrixAlgebras.R002823

open OpenTanuki

/-- Over the field with two elements, the product has border rank at most 14. -/
theorem main : borderRank (Tensor.upperTimesSymmetric (R := ZMod 2) 3) ≤ 14 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002815.rank_le (ZMod 2))

end MatrixAlgebras.R002823
