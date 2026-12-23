import MatrixAlgebras.R002713.Main

/-! Over every field of characteristic zero, the product of a symmetric 3 × 3 matrix and a dense 3 × 3 matrix has border rank at most 18. -/

namespace MatrixAlgebras.R002715

open OpenTanuki

/-- Over every field of characteristic zero, the product has border rank at most 18. -/
theorem main (F : Type*) [Field F] [CharZero F] : borderRank (Tensor.symmetricTimesDense (R := F) 3 3) ≤ 18 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002713.rank_le F)

end MatrixAlgebras.R002715
