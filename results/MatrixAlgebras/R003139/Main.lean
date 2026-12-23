import MatrixAlgebras.R003137.Main

/-! Over every field of characteristic zero, the product of two symmetric 5 × 5 matrices has border rank at most 59. -/

namespace MatrixAlgebras.R003139

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 59. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.symmetricTimesSymmetric (R := F) 5) ≤ 59 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003137.rank_le F)

end MatrixAlgebras.R003139
