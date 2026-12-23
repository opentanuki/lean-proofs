import MatrixAlgebras.R002803.Main

/-! Over every field of characteristic zero, the product of an upper triangular and a lower triangular 3 × 3 matrix has border rank at most 13. -/

namespace MatrixAlgebras.R002805

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 13. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.upperTimesLower (R := F) 3) ≤ 13 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002803.rank_le F)

end MatrixAlgebras.R002805
