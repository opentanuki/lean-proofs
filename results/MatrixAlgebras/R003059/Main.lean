import MatrixAlgebras.R003047.Main

/-! Over the field with three elements, the product of a zero-diagonal skew-symmetric 4 × 4 matrix and a dense 4 × 4 matrix has tensor rank at most 36. -/

namespace MatrixAlgebras.R003059

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 36. -/
theorem main : tensorRank (Tensor.skewTimesDense (R := ZMod 3) 4 4) ≤ 36 :=
  MatrixAlgebras.R003047.rank_le (ZMod 3)

end MatrixAlgebras.R003059
