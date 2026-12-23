import MatrixAlgebras.R003047.Main

/-! Over the field with two elements, the product of a zero-diagonal skew-symmetric 4 × 4 matrix and a dense 4 × 4 matrix has tensor rank at most 36. -/

namespace MatrixAlgebras.R003053

open OpenTanuki

/-- Over the field with two elements, the product has tensor rank at most 36. -/
theorem main : tensorRank (Tensor.skewTimesDense (R := ZMod 2) 4 4) ≤ 36 :=
  MatrixAlgebras.R003047.rank_le (ZMod 2)

end MatrixAlgebras.R003053
