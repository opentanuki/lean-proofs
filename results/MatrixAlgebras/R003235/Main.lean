import MatrixAlgebras.R003221.Main

/-! Over the field with three elements, the product of an upper triangular and a symmetric 5 × 5 matrix has border rank at most 52. -/

namespace MatrixAlgebras.R003235

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 52. -/
theorem main : borderRank (Tensor.upperTimesSymmetric (R := ZMod 3) 5) ≤ 52 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003221.rank_le (ZMod 3))

end MatrixAlgebras.R003235
