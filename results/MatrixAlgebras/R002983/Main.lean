import MatrixAlgebras.R002981.Main

/-! Over every field of characteristic zero, the product of an upper triangular and a diagonal-plus-skew 4 × 4 matrix has border rank at most 29. -/

namespace MatrixAlgebras.R002983

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 29. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.upperTimesDiagSkew (R := F) 4) ≤ 29 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002981.rank_le F)

end MatrixAlgebras.R002983
