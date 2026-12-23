import MatrixAlgebras.R002731.Main

/-! Over every field of characteristic zero, the product of a symmetric and a diagonal-plus-skew 3 × 3 matrix has border rank at most 14. -/

namespace MatrixAlgebras.R002733

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 14. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.symmetricTimesDiagSkew (R := F) 3) ≤ 14 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002731.rank_le F (isUnit_iff_ne_zero.mpr (by norm_num)))

end MatrixAlgebras.R002733
