import MatrixAlgebras.R002981.Main

/-! Over the field with three elements, the product of an upper triangular and a diagonal-plus-skew 4 × 4 matrix has tensor rank at most 29. -/

namespace MatrixAlgebras.R002987

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 29. -/
theorem main : tensorRank (Tensor.upperTimesDiagSkew (R := ZMod 3) 4) ≤ 29 :=
  MatrixAlgebras.R002981.rank_le (ZMod 3)

end MatrixAlgebras.R002987
