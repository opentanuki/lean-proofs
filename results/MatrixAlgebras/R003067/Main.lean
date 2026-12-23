import MatrixAlgebras.R003065.Main

/-! Over every field of characteristic zero, the product of two zero-diagonal skew-symmetric 4 × 4 matrices has border rank at most 20. -/

namespace MatrixAlgebras.R003067

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 20. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.skewTimesSkew (R := F) 4) ≤ 20 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003065.rank_le F (isUnit_iff_ne_zero.mpr (by norm_num)))

end MatrixAlgebras.R003067
