import MatrixAlgebras.R003107.Main

/-! Over every field of characteristic zero, the product of a symmetric 5 × 5 matrix and a dense 5 × 5 matrix has border rank at most 75. -/

namespace MatrixAlgebras.R003109

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 75. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.symmetricTimesDense (R := F) 5 5) ≤ 75 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003107.rank_le F)

end MatrixAlgebras.R003109
