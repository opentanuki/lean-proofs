import MatrixAlgebras.R003203.Main

/-! Over the field with three elements, the product of an upper triangular and a lower triangular 5 × 5 matrix has border rank at most 47. -/

namespace MatrixAlgebras.R003217

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 47. -/
theorem main : borderRank (Tensor.upperTimesLower (R := ZMod 3) 5) ≤ 47 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003203.rank_le (ZMod 3))

end MatrixAlgebras.R003217
