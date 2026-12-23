import MatrixAlgebras.R003221.Main

/-! Over the field with two elements, the product of an upper triangular and a symmetric 5 × 5 matrix has tensor rank at most 52. -/

namespace MatrixAlgebras.R003227

open OpenTanuki

/-- Over the field with two elements, the product has tensor rank at most 52. -/
theorem main : tensorRank (Tensor.upperTimesSymmetric (R := ZMod 2) 5) ≤ 52 :=
  MatrixAlgebras.R003221.rank_le (ZMod 2)

end MatrixAlgebras.R003227
