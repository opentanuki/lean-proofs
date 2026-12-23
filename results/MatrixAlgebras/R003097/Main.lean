import MatrixAlgebras.R003095.Main

/-! Over every field of characteristic zero, the product of two diagonal-plus-skew 5 × 5 matrices has border rank at most 68. -/

namespace MatrixAlgebras.R003097

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 68. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.diagSkewTimesDiagSkew (R := F) 5) ≤ 68 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003095.rank_le F)

end MatrixAlgebras.R003097
