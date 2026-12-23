import MatrixAlgebras.R003239.Main

/-! Over every field of characteristic zero, the product of an upper triangular and a zero-diagonal skew-symmetric 5 × 5 matrix has border rank at most 45. -/

namespace MatrixAlgebras.R003241

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 45. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.upperTimesSkew (R := F) 5) ≤ 45 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003239.rank_le F)

end MatrixAlgebras.R003241
