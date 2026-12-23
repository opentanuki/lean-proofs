import MatrixAlgebras.R003257.Main

/-! Over the field with two elements, the product of a zero-diagonal skew-symmetric 5 × 5 matrix and a dense 5 × 5 matrix has tensor rank at most 70. -/

namespace MatrixAlgebras.R003263

open OpenTanuki

/-- Over the field with two elements, the product has tensor rank at most 70. -/
theorem main : tensorRank (Tensor.skewTimesDense (R := ZMod 2) 5 5) ≤ 70 :=
  MatrixAlgebras.R003257.rank_le (ZMod 2)

end MatrixAlgebras.R003263
