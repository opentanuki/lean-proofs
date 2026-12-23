import MatrixAlgebras.R002791.Main

/-! Over every field of characteristic zero, the product of an upper triangular and a diagonal-plus-skew 3 × 3 matrix has border rank at most 14. -/

namespace MatrixAlgebras.R002793

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 14. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.upperTimesDiagSkew (R := F) 3) ≤ 14 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002791.rank_le F)

end MatrixAlgebras.R002793
