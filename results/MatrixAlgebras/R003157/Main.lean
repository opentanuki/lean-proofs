import MatrixAlgebras.R003155.Main

/-! Over every field of characteristic zero, the product of a symmetric and a zero-diagonal skew-symmetric 5 × 5 matrix has border rank at most 50. -/

namespace MatrixAlgebras.R003157

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 50. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.symmetricTimesSkew (R := F) 5) ≤ 50 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003155.rank_le F)

end MatrixAlgebras.R003157
