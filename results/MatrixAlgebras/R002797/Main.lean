import MatrixAlgebras.R002791.Main

/-! Over the field with three elements, the product of an upper triangular and a diagonal-plus-skew 3 × 3 matrix has tensor rank at most 14. -/

namespace MatrixAlgebras.R002797

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 14. -/
theorem main : tensorRank (Tensor.upperTimesDiagSkew (R := ZMod 3) 3) ≤ 14 :=
  MatrixAlgebras.R002791.rank_le (ZMod 3)

end MatrixAlgebras.R002797
