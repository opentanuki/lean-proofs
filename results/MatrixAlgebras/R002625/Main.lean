import MatrixAlgebras.R002623.Main

/-! Over every field of characteristic zero, the product of an upper triangular and a lower triangular 2 × 2 matrix has border rank at most 5. -/

namespace MatrixAlgebras.R002625

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 5. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.upperTimesLower (R := F) 2) ≤ 5 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002623.rank_le F)

end MatrixAlgebras.R002625
