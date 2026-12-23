import MatrixAlgebras.R003047.Main

/-! Over every field of characteristic zero, the product of a zero-diagonal skew-symmetric 4 × 4 matrix and a dense 4 × 4 matrix has border rank at most 36. -/

namespace MatrixAlgebras.R003049

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 36. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.skewTimesDense (R := F) 4 4) ≤ 36 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003047.rank_le F)

end MatrixAlgebras.R003049
