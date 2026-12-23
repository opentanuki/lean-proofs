import MatrixAlgebras.R002815.Main

/-! Over the field with three elements, the product of an upper triangular and a symmetric 3 × 3 matrix has tensor rank at most 14. -/

namespace MatrixAlgebras.R002827

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 14. -/
theorem main : tensorRank (Tensor.upperTimesSymmetric (R := ZMod 3) 3) ≤ 14 :=
  MatrixAlgebras.R002815.rank_le (ZMod 3)

end MatrixAlgebras.R002827
