import MatrixAlgebras.R002803.Main

/-! Over the field with three elements, the product of an upper triangular and a lower triangular 3 × 3 matrix has tensor rank at most 13. -/

namespace MatrixAlgebras.R002809

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 13. -/
theorem main : tensorRank (Tensor.upperTimesLower (R := ZMod 3) 3) ≤ 13 :=
  MatrixAlgebras.R002803.rank_le (ZMod 3)

end MatrixAlgebras.R002809
