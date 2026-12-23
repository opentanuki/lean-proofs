import MatrixAlgebras.R002583.Main

/-! Over the field with two elements, the product of two symmetric 2 × 2 matrices has border rank at most 6. -/

namespace MatrixAlgebras.R002585

open OpenTanuki

/-- Over the field with two elements, the product has border rank at most 6. -/
theorem main : borderRank (Tensor.symmetricTimesSymmetric (R := ZMod 2) 2) ≤ 6 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002583.rank_le (ZMod 2))

end MatrixAlgebras.R002585
