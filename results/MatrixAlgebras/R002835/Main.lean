import MatrixAlgebras.R002833.Main

/-! Over every field of characteristic zero, the product of an upper triangular and a zero-diagonal skew-symmetric 3 × 3 matrix has border rank at most 10. -/

namespace MatrixAlgebras.R002835

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 10. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.upperTimesSkew (R := F) 3) ≤ 10 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002833.rank_le F (isUnit_iff_ne_zero.mpr (by norm_num)))

end MatrixAlgebras.R002835
