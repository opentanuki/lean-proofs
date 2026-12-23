import MatrixAlgebras.R002945.Main

/-! Over every field of characteristic zero, the product of a symmetric and a zero-diagonal skew-symmetric 4 × 4 matrix has border rank at most 24. -/

namespace MatrixAlgebras.R002947

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 24. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.symmetricTimesSkew (R := F) 4) ≤ 24 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002945.rank_le F (isUnit_iff_ne_zero.mpr (by norm_num)))

end MatrixAlgebras.R002947
