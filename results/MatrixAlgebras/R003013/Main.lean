import MatrixAlgebras.R003011.Main

/-! Over every field of characteristic zero, the product of an upper triangular and a symmetric 4 × 4 matrix has border rank at most 28. -/

namespace MatrixAlgebras.R003013

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 28. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.upperTimesSymmetric (R := F) 4) ≤ 28 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003011.rank_le F (isUnit_iff_ne_zero.mpr (by norm_num)))

end MatrixAlgebras.R003013
