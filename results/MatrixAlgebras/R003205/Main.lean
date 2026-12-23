import MatrixAlgebras.R003203.Main

/-! Over every field of characteristic zero, the product of an upper triangular and a lower triangular 5 × 5 matrix has border rank at most 47. -/

namespace MatrixAlgebras.R003205

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 47. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.upperTimesLower (R := F) 5) ≤ 47 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003203.rank_le F)

end MatrixAlgebras.R003205
