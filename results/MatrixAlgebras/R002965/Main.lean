import MatrixAlgebras.R002963.Main

/-! Over every field of characteristic zero, the product of an upper triangular 4 × 4 matrix and a dense 4 × 4 matrix has border rank at most 34. -/

namespace MatrixAlgebras.R002965

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 34. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.upperTimesDense (R := F) 4 4) ≤ 34 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002963.rank_le F)

end MatrixAlgebras.R002965
