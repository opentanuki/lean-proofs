import MatrixAlgebras.R003173.Main

/-! Over every field of characteristic zero, the product of an upper triangular 5 × 5 matrix and a dense 5 × 5 matrix has border rank at most 63. -/

namespace MatrixAlgebras.R003175

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 63. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.upperTimesDense (R := F) 5 5) ≤ 63 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003173.rank_le F)

end MatrixAlgebras.R003175
