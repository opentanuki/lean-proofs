import MatrixAlgebras.R003275.Main

/-! Over every field of characteristic zero, the product of two zero-diagonal skew-symmetric 5 × 5 matrices has border rank at most 48. -/

namespace MatrixAlgebras.R003277

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 48. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.skewTimesSkew (R := F) 5) ≤ 48 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003275.rank_le F)

end MatrixAlgebras.R003277
