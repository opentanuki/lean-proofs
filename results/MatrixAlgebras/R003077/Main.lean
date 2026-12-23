import MatrixAlgebras.R003065.Main

/-! Over the field with three elements, the product of two zero-diagonal skew-symmetric 4 × 4 matrices has tensor rank at most 20. -/

namespace MatrixAlgebras.R003077

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 20. -/
theorem main : tensorRank (Tensor.skewTimesSkew (R := ZMod 3) 4) ≤ 20 :=
  MatrixAlgebras.R003065.rank_le (ZMod 3) (isUnit_iff_ne_zero.mpr (by decide))

end MatrixAlgebras.R003077
