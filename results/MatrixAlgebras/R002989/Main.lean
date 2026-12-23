import MatrixAlgebras.R002981.Main

/-! Over the field with three elements, the product of an upper triangular and a diagonal-plus-skew 4 × 4 matrix has border rank at most 29. -/

namespace MatrixAlgebras.R002989

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 29. -/
theorem main : borderRank (Tensor.upperTimesDiagSkew (R := ZMod 3) 4) ≤ 29 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002981.rank_le (ZMod 3))

end MatrixAlgebras.R002989
