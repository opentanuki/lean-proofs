import MatrixAlgebras.R002755.Main

/-! Over every field of characteristic zero, the product of a symmetric and a zero-diagonal skew-symmetric 3 × 3 matrix has border rank at most 11. -/

namespace MatrixAlgebras.R002757

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 11. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.symmetricTimesSkew (R := F) 3) ≤ 11 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002755.rank_le F)

end MatrixAlgebras.R002757
