import MatrixAlgebras.R003257.Main

/-! Over every field of characteristic zero, the product of a zero-diagonal skew-symmetric 5 × 5 matrix and a dense 5 × 5 matrix has border rank at most 70. -/

namespace MatrixAlgebras.R003259

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 70. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.skewTimesDense (R := F) 5 5) ≤ 70 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003257.rank_le F)

end MatrixAlgebras.R003259
