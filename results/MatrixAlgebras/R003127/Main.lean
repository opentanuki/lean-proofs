import MatrixAlgebras.R003125.Main

/-! Over every field of characteristic zero, the product of a symmetric and a diagonal-plus-skew 5 × 5 matrix has border rank at most 64. -/

namespace MatrixAlgebras.R003127

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 64. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.symmetricTimesDiagSkew (R := F) 5) ≤ 64 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003125.rank_le F)

end MatrixAlgebras.R003127
