import MatrixAlgebras.R003155.Main

/-! Over the field with two elements, the product of a symmetric and a zero-diagonal skew-symmetric 5 × 5 matrix has tensor rank at most 50. -/

namespace MatrixAlgebras.R003161

open OpenTanuki

/-- Over the field with two elements, the product has tensor rank at most 50. -/
theorem main : tensorRank (Tensor.symmetricTimesSkew (R := ZMod 2) 5) ≤ 50 :=
  MatrixAlgebras.R003155.rank_le (ZMod 2)

end MatrixAlgebras.R003161
