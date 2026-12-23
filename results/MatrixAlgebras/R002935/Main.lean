import MatrixAlgebras.R002933.Main

/-! Over the field with two elements, the product of two symmetric 4 × 4 matrices has border rank at most 32. -/

namespace MatrixAlgebras.R002935

open OpenTanuki

/-- Over the field with two elements, the product has border rank at most 32. -/
theorem main : borderRank (Tensor.symmetricTimesSymmetric (R := ZMod 2) 4) ≤ 32 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002933.rank_le (ZMod 2))

end MatrixAlgebras.R002935
