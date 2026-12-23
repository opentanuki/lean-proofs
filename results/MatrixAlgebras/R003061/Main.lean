import MatrixAlgebras.R003047.Main

/-! Over the field with three elements, the product of a zero-diagonal skew-symmetric 4 × 4 matrix and a dense 4 × 4 matrix has border rank at most 36. -/

namespace MatrixAlgebras.R003061

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 36. -/
theorem main : borderRank (Tensor.skewTimesDense (R := ZMod 3) 4 4) ≤ 36 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003047.rank_le (ZMod 3))

end MatrixAlgebras.R003061
