import MatrixAlgebras.R002773.Main

/-! Over the field with two elements, the product of an upper triangular 3 × 3 matrix and a dense 3 × 3 matrix has tensor rank at most 17. -/

namespace MatrixAlgebras.R002779

open OpenTanuki

/-- Over the field with two elements, the product has tensor rank at most 17. -/
theorem main : tensorRank (Tensor.upperTimesDense (R := ZMod 2) 3 3) ≤ 17 :=
  MatrixAlgebras.R002773.rank_le (ZMod 2)

end MatrixAlgebras.R002779
