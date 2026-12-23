import MatrixAlgebras.R002773.Main

/-! Over every field of characteristic zero, the product of an upper triangular 3 × 3 matrix and a dense 3 × 3 matrix has border rank at most 17. -/

namespace MatrixAlgebras.R002775

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 17. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.upperTimesDense (R := F) 3 3) ≤ 17 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002773.rank_le F)

end MatrixAlgebras.R002775
