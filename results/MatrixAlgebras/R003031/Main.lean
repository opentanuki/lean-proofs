import MatrixAlgebras.R003029.Main

/-! Over every field of characteristic zero, the product of an upper triangular and a zero-diagonal skew-symmetric 4 × 4 matrix has border rank at most 24. -/

namespace MatrixAlgebras.R003031

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 24. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.upperTimesSkew (R := F) 4) ≤ 24 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003029.rank_le F)

end MatrixAlgebras.R003031
