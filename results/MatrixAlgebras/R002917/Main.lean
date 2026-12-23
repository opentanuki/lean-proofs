import MatrixAlgebras.R002915.Main

/-! Over every field of characteristic zero, the product of a symmetric and a diagonal-plus-skew 4 × 4 matrix has border rank at most 31. -/

namespace MatrixAlgebras.R002917

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 31. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.symmetricTimesDiagSkew (R := F) 4) ≤ 31 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002915.rank_le F (isUnit_iff_ne_zero.mpr (by norm_num)))

end MatrixAlgebras.R002917
