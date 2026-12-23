import MatrixAlgebras.R003107.Main

/-! Over the field with three elements, the product of a symmetric 5 × 5 matrix and a dense 5 × 5 matrix has tensor rank at most 75. -/

namespace MatrixAlgebras.R003119

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 75. -/
theorem main : tensorRank (Tensor.symmetricTimesDense (R := ZMod 3) 5 5) ≤ 75 :=
  MatrixAlgebras.R003107.rank_le (ZMod 3)

end MatrixAlgebras.R003119
