import MatrixAlgebras.R003029.Main

/-! Over the field with two elements, the product of an upper triangular and a zero-diagonal skew-symmetric 4 × 4 matrix has tensor rank at most 24. -/

namespace MatrixAlgebras.R003035

open OpenTanuki

/-- Over the field with two elements, the product has tensor rank at most 24. -/
theorem main : tensorRank (Tensor.upperTimesSkew (R := ZMod 2) 4) ≤ 24 :=
  MatrixAlgebras.R003029.rank_le (ZMod 2)

end MatrixAlgebras.R003035
