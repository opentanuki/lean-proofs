import MatrixAlgebras.R003239.Main

/-! Over the field with three elements, the product of an upper triangular and a zero-diagonal skew-symmetric 5 × 5 matrix has tensor rank at most 45. -/

namespace MatrixAlgebras.R003251

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 45. -/
theorem main : tensorRank (Tensor.upperTimesSkew (R := ZMod 3) 5) ≤ 45 :=
  MatrixAlgebras.R003239.rank_le (ZMod 3)

end MatrixAlgebras.R003251
