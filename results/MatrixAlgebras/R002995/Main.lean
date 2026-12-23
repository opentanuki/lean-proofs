import MatrixAlgebras.R002993.Main

/-! Over every field of characteristic zero, the product of an upper triangular and a lower triangular 4 × 4 matrix has border rank at most 27. -/

namespace MatrixAlgebras.R002995

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 27. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.upperTimesLower (R := F) 4) ≤ 27 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002993.rank_le F)

end MatrixAlgebras.R002995
