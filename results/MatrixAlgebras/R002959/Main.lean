import MatrixAlgebras.R002945.Main

/-! Over the field with three elements, the product of a symmetric and a zero-diagonal skew-symmetric 4 × 4 matrix has border rank at most 24. -/

namespace MatrixAlgebras.R002959

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 24. -/
theorem main : borderRank (Tensor.symmetricTimesSkew (R := ZMod 3) 4) ≤ 24 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002945.rank_le (ZMod 3) (isUnit_iff_ne_zero.mpr (by decide)))

end MatrixAlgebras.R002959
