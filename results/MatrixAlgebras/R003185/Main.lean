import MatrixAlgebras.R003173.Main

/-! Over the field with three elements, the product of an upper triangular 5 × 5 matrix and a dense 5 × 5 matrix has tensor rank at most 63. -/

namespace MatrixAlgebras.R003185

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 63. -/
theorem main : tensorRank (Tensor.upperTimesDense (R := ZMod 3) 5 5) ≤ 63 :=
  MatrixAlgebras.R003173.rank_le (ZMod 3)

end MatrixAlgebras.R003185
