import MatrixAlgebras.R002623.Main

/-! Over the field with three elements, the product of an upper triangular and a lower triangular 2 × 2 matrix has tensor rank at most 5. -/

namespace MatrixAlgebras.R002635

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 5. -/
theorem main : tensorRank (Tensor.upperTimesLower (R := ZMod 3) 2) ≤ 5 :=
  MatrixAlgebras.R002623.rank_le (ZMod 3)

end MatrixAlgebras.R002635
