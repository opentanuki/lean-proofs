import MatrixAlgebras.R003239.Main

/-! Over the field with two elements, the product of an upper triangular and a zero-diagonal skew-symmetric 5 × 5 matrix has tensor rank at most 45. -/

namespace MatrixAlgebras.R003245

open OpenTanuki

/-- Over the field with two elements, the product has tensor rank at most 45. -/
theorem main : tensorRank (Tensor.upperTimesSkew (R := ZMod 2) 5) ≤ 45 :=
  MatrixAlgebras.R003239.rank_le (ZMod 2)

end MatrixAlgebras.R003245
