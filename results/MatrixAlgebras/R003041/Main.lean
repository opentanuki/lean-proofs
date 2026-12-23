import MatrixAlgebras.R003029.Main

/-! Over the field with three elements, the product of an upper triangular and a zero-diagonal skew-symmetric 4 × 4 matrix has tensor rank at most 24. -/

namespace MatrixAlgebras.R003041

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 24. -/
theorem main : tensorRank (Tensor.upperTimesSkew (R := ZMod 3) 4) ≤ 24 :=
  MatrixAlgebras.R003029.rank_le (ZMod 3)

end MatrixAlgebras.R003041
