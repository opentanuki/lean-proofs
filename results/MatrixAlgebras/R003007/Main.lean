import MatrixAlgebras.R002993.Main

/-! Over the field with three elements, the product of an upper triangular and a lower triangular 4 × 4 matrix has border rank at most 27. -/

namespace MatrixAlgebras.R003007

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 27. -/
theorem main : borderRank (Tensor.upperTimesLower (R := ZMod 3) 4) ≤ 27 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002993.rank_le (ZMod 3))

end MatrixAlgebras.R003007
