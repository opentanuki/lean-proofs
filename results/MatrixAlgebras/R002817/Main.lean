import MatrixAlgebras.R002815.Main

/-! Over every field of characteristic zero, the product of an upper triangular and a symmetric 3 × 3 matrix has border rank at most 14. -/

namespace MatrixAlgebras.R002817

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 14. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.upperTimesSymmetric (R := F) 3) ≤ 14 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002815.rank_le F)

end MatrixAlgebras.R002817
