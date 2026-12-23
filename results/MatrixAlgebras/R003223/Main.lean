import MatrixAlgebras.R003221.Main

/-! Over every field of characteristic zero, the product of an upper triangular and a symmetric 5 × 5 matrix has border rank at most 52. -/

namespace MatrixAlgebras.R003223

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 52. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.upperTimesSymmetric (R := F) 5) ≤ 52 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003221.rank_le F)

end MatrixAlgebras.R003223
