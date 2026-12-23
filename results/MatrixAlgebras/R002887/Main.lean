import MatrixAlgebras.R002885.Main

/-! Over every field of characteristic zero, the product of two diagonal-plus-skew 4 × 4 matrices has border rank at most 33. -/

namespace MatrixAlgebras.R002887

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 33. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.diagSkewTimesDiagSkew (R := F) 4) ≤ 33 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002885.rank_le F (isUnit_iff_ne_zero.mpr (by norm_num)))

end MatrixAlgebras.R002887
