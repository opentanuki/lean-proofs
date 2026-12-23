import MatrixAlgebras.R003191.Main

/-! Over every field of characteristic zero, the product of an upper triangular and a diagonal-plus-skew 5 × 5 matrix has border rank at most 54. -/

namespace MatrixAlgebras.R003193

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 54. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.upperTimesDiagSkew (R := F) 5) ≤ 54 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003191.rank_le F)

end MatrixAlgebras.R003193
