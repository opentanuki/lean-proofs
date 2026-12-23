import MatrixAlgebras.R002897.Main

/-! Over the field with three elements, the product of a symmetric 4 × 4 matrix and a dense 4 × 4 matrix has tensor rank at most 40. -/

namespace MatrixAlgebras.R002909

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 40. -/
theorem main : tensorRank (Tensor.symmetricTimesDense (R := ZMod 3) 4 4) ≤ 40 :=
  MatrixAlgebras.R002897.rank_le (ZMod 3)

end MatrixAlgebras.R002909
