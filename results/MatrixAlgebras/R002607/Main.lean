import MatrixAlgebras.R002605.Main

/-! Over every field of characteristic zero, the product of an upper triangular 2 × 2 matrix and a dense 2 × 2 matrix has border rank at most 6. -/

namespace MatrixAlgebras.R002607

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 6. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.upperTimesDense (R := F) 2 2) ≤ 6 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002605.rank_le F)

end MatrixAlgebras.R002607
