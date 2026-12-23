import MatrixAlgebras.R003191.Main

/-! Over the field with three elements, the product of an upper triangular and a diagonal-plus-skew 5 × 5 matrix has tensor rank at most 54. -/

namespace MatrixAlgebras.R003197

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 54. -/
theorem main : tensorRank (Tensor.upperTimesDiagSkew (R := ZMod 3) 5) ≤ 54 :=
  MatrixAlgebras.R003191.rank_le (ZMod 3)

end MatrixAlgebras.R003197
