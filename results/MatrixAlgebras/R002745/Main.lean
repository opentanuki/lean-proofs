import MatrixAlgebras.R002743.Main

/-! Over every field of characteristic zero, the product of two symmetric 3 × 3 matrices has border rank at most 14. -/

namespace MatrixAlgebras.R002745

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 14. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.symmetricTimesSymmetric (R := F) 3) ≤ 14 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002743.rank_le F (isUnit_iff_ne_zero.mpr (by norm_num)))

end MatrixAlgebras.R002745
