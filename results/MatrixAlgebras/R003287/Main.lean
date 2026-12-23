import MatrixAlgebras.R003275.Main

/-! Over the field with three elements, the product of two zero-diagonal skew-symmetric 5 × 5 matrices has tensor rank at most 48. -/

namespace MatrixAlgebras.R003287

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 48. -/
theorem main : tensorRank (Tensor.skewTimesSkew (R := ZMod 3) 5) ≤ 48 :=
  MatrixAlgebras.R003275.rank_le (ZMod 3)

end MatrixAlgebras.R003287
