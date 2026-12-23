import MatrixAlgebras.R002897.Main

/-! Over every field of characteristic zero, the product of a symmetric 4 × 4 matrix and a dense 4 × 4 matrix has border rank at most 40. -/

namespace MatrixAlgebras.R002899

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 40. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.symmetricTimesDense (R := F) 4 4) ≤ 40 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002897.rank_le F)

end MatrixAlgebras.R002899
