import MatrixAlgebras.R002927.Main

/-! Over every field of characteristic zero, the product of two symmetric 4 × 4 matrices has border rank at most 30. -/

namespace MatrixAlgebras.R002929

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 30. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.symmetricTimesSymmetric (R := F) 4) ≤ 30 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002927.rank_le F (isUnit_iff_ne_zero.mpr (by norm_num)))

end MatrixAlgebras.R002929
