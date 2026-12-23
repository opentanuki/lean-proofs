import MatrixAlgebras.R003017.Main

/-! Over the field with two elements, the product of an upper triangular and a symmetric 4 × 4 matrix has border rank at most 29. -/

namespace MatrixAlgebras.R003019

open OpenTanuki

/-- Over the field with two elements, the product has border rank at most 29. -/
theorem main : borderRank (Tensor.upperTimesSymmetric (R := ZMod 2) 4) ≤ 29 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003017.rank_le (ZMod 2))

end MatrixAlgebras.R003019
