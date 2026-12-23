import MatrixAlgebras.R002701.Main

/-! Over every field of characteristic zero, the product of two diagonal-plus-skew 3 × 3 matrices has border rank at most 15. -/

namespace MatrixAlgebras.R002703

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 15. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.diagSkewTimesDiagSkew (R := F) 3) ≤ 15 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002701.rank_le F)

end MatrixAlgebras.R002703
