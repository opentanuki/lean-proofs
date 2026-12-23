import MatrixAlgebras.R003137.Main

/-! Over the field with two elements, the product of two symmetric 5 × 5 matrices has border rank at most 59. -/

namespace MatrixAlgebras.R003145

open OpenTanuki

/-- Over the field with two elements, the product has border rank at most 59. -/
theorem main : borderRank (Tensor.symmetricTimesSymmetric (R := ZMod 2) 5) ≤ 59 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003137.rank_le (ZMod 2))

end MatrixAlgebras.R003145
