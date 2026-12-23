import MatrixAlgebras.R002791.Main

/-! Over the field with three elements, the product of an upper triangular and a diagonal-plus-skew 3 × 3 matrix has border rank at most 14. -/

namespace MatrixAlgebras.R002799

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 14. -/
theorem main : borderRank (Tensor.upperTimesDiagSkew (R := ZMod 3) 3) ≤ 14 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002791.rank_le (ZMod 3))

end MatrixAlgebras.R002799
